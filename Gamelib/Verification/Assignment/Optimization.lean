import Gamelib.Verification.Assignment.Constraints
import Gamelib.Verification.Assignment.Basic

namespace Gamelib.Assignment

variable {A : Type} (compatible : A → A → Bool)

-- A different first choice can change the final test even if it permits
-- exactly the same suffixes. Keep every compatible candidate in this search.
private def searchWhere : Nat → List (List A) → (List A → Bool) → Option (List A)
  | _, [], accept => if accept [] then some [] else none
  | 0, _ :: _, _ => none
  | fuel+1, row :: rest, accept =>
    row.findSome? fun x =>
      let next := rest.map (List.filter (compatible x))
      if next.any List.isEmpty then none
      else (searchWhere fuel next (fun xs => accept (x::xs))).map (x :: ·)

/-- Require a predicate on the whole assignment in addition to pairwise rules.
Try rows and their entries in input order. -/
def solveWhere (rows : List (List A)) (accept : List A → Bool) :=
  searchWhere compatible rows.length rows accept

theorem solveWhere_spec (rows : List (List A)) (accept : List A → Bool) :
    match solveWhere compatible rows accept with
    | some xs => Valid compatible rows xs ∧ accept xs
    | none => ∀ xs, Valid compatible rows xs → accept xs = false := by
  unfold solveWhere
  generalize len : rows.length = fuel
  induction fuel generalizing rows accept with
  | zero =>
    simp at len
    subst rows
    rw [searchWhere]
    cases h : accept [] with
    | true => simp [Valid,Picks,h]
    | false =>
      intro xs valid
      cases xs with
      | nil => exact h
      | cons => exact valid.1.elim
  | succ fuel ih =>
    cases rows with
    | nil => contradiction
    | cons row rest =>
      simp at len
      rw [searchWhere]
      split
      · rename_i hit
        obtain ⟨x,mem,eq⟩ := List.exists_of_findSome?_eq_some hit
        dsimp only at eq
        split at eq
        · contradiction
        obtain ⟨xs,found,rfl⟩ := Option.map_eq_some_iff.mp eq
        have ok := ih (rest.map (List.filter (compatible x))) (fun ys => accept (x::ys))
          (by simp [len])
        rw [found] at ok
        exact ⟨(valid_cons ..).mpr ⟨mem,ok.1⟩,ok.2⟩
      · rename_i miss
        intro xs valid
        cases xs with
        | nil => exact valid.1.elim
        | cons x xs =>
          obtain ⟨mem,tail⟩ := (valid_cons ..).mp valid
          have no := List.findSome?_eq_none_iff.mp miss x mem
          simp [valid_nonempty compatible tail] at no
          have bad := ih (rest.map (List.filter (compatible x))) (fun ys => accept (x::ys))
            (by simp [len])
          rw [no] at bad
          exact bad xs tail

/-- Count selected entries satisfying a predicate. Each row contributes at most one. -/
structure CountRule (A : Type) where
  test : A → Bool
  count : Interval Nat

def CountRule.accepts (rule : CountRule A) (xs : List A) :=
  decide (rule.count.contains (xs.countP rule.test))

-- Every remaining row whose candidates all match forces one hit. Only rows
-- with at least one matching candidate can contribute to the maximum.
private def countsPossible (rules : List (CountRule A)) (rev : List A) (rows : List (List A)) :=
  rules.all fun r =>
    let n := rev.countP r.test
    n + rows.countP (fun row => row.all r.test) ≤ r.count.last &&
      r.count.first ≤ n + rows.countP (fun row => row.any r.test)

private theorem count_bounds (test : A → Bool) {rows : List (List A)} {xs : List A}
    (picks : Picks rows xs) :
    rows.countP (fun row => row.all test) ≤ xs.countP test ∧
    xs.countP test ≤ rows.countP (fun row => row.any test) := by
  induction rows generalizing xs with
  | nil => cases xs <;> simp_all [Picks]
  | cons row rest ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨mem,tail⟩ := picks
      have bounds := ih tail
      have forced : row.all test → test x := fun h => List.all_eq_true.mp h x mem
      have can : test x → row.any test := fun h => List.any_eq_true.mpr ⟨x,mem,h⟩
      simp only [List.countP_cons]
      grind

private theorem possible_of_valid {rules : List (CountRule A)} {rev xs : List A}
    {rows : List (List A)} (picks : Picks rows xs)
    (pass : rules.all fun r => r.accepts (rev ++ xs)) : countsPossible rules rev rows := by
  apply List.all_eq_true.mpr
  intro r mem
  have ok := List.all_eq_true.mp pass r mem
  have bounds := count_bounds r.test picks
  simp only [CountRule.accepts,decide_eq_true_eq,Interval.contains,List.countP_append] at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

-- A change of predicate can lose at most one hit per row with a candidate
-- that passes the first test but fails the second.
private def losses (rows : List (List A)) (p q : A → Bool) :=
  rows.countP fun row => row.any fun x => p x && !q x

-- A row in which every choice switches from a miss to a hit offsets one loss.
private def gains (rows : List (List A)) (p q : A → Bool) :=
  rows.countP fun row => row.all fun x => !p x && q x

private theorem loss_bound (p q : A → Bool) {rows : List (List A)} {xs : List A}
    (picks : Picks rows xs) :
    xs.countP p + gains rows p q ≤ xs.countP q + losses rows p q := by
  unfold losses gains
  induction rows generalizing xs with
  | nil => cases xs <;> simp_all [Picks]
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨mem,tail⟩ := picks
      have step := ih tail
      have lost : p x → ¬q x → row.any (fun y => p y && !q y) :=
        fun hp hq => List.any_eq_true.mpr ⟨x,mem,by simp [hp,hq]⟩
      have gain : row.all (fun y => !p y && q y) → (!p x && q x) :=
        fun all => List.all_eq_true.mp all x mem
      simp only [List.countP_cons]
      grind

/-- Certify a count from rows and required counts. Each bound can use a
different rule or its complement. True also covers impossible premises.
False leaves the question open when several rules interact. -/
def CountRule.impliedBy (target : CountRule A) (rows : List (List A))
    (rules : List (CountRule A)) : Bool :=
  ((target.count.first ≤ rows.countP (fun row => row.all target.test) ||
    rules.any fun r =>
      let inv := fun x => decide (¬r.test x)
      target.count.first + losses rows r.test target.test ≤
        r.count.first + gains rows r.test target.test ||
      target.count.first + losses rows inv target.test + r.count.last ≤
        rows.length + gains rows inv target.test) &&
  (rows.countP (fun row => row.any target.test) ≤ target.count.last ||
    rules.any fun r =>
      let inv := fun x => decide (¬r.test x)
      r.count.last + losses rows target.test r.test ≤
        target.count.last + gains rows target.test r.test ||
      rows.length + losses rows target.test inv ≤
        target.count.last + gains rows target.test inv + r.count.first)) ||
  rows.any List.isEmpty || !countsPossible rules [] rows

theorem CountRule.accepts_of_impliedBy (target : CountRule A) {rows : List (List A)}
    {rules : List (CountRule A)} {xs : List A} (cert : target.impliedBy rows rules)
    (picks : Picks rows xs) (ok : ∀ r ∈ rules, r.accepts xs) : target.accepts xs := by
  have direct := count_bounds target.test picks
  have feasible : countsPossible rules [] rows :=
    possible_of_valid picks (by simpa [List.all_eq_true] using ok)
  have nonempty : ¬rows.any List.isEmpty := by
    intro empty
    obtain ⟨row,mem,h⟩ := List.any_eq_true.mp empty
    have bound := (count_bounds (fun _ => false) picks).1
    simp only [List.countP_false,Function.const,Nat.le_zero_eq,List.countP_eq_zero] at bound
    exact bound row mem (by simp [List.isEmpty_iff.mp h])
  simp only [impliedBy,feasible,nonempty,Bool.not_true,Bool.or_false,
    Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at cert
  simp only [accepts,decide_eq_true_eq,Interval.contains] at ok ⊢
  constructor
  · rcases cert.1 with bound | ⟨r,mem,bound⟩
    · exact Nat.le_trans bound direct.1
    · have limits := ok r mem
      have len := List.length_eq_countP_add_countP r.test (l := xs)
      rw [picks.length_eq] at len
      have diff := loss_bound r.test target.test picks
      have inv := loss_bound (fun x => decide (¬r.test x)) target.test picks
      omega
  · rcases cert.2 with bound | ⟨r,mem,bound⟩
    · exact Nat.le_trans direct.2 bound
    · have limits := ok r mem
      have len := List.length_eq_countP_add_countP r.test (l := xs)
      rw [picks.length_eq] at len
      have diff := loss_bound target.test r.test picks
      have inv := loss_bound target.test (fun x => decide (¬r.test x)) picks
      omega

-- Discard a branch if all completions fall inside a forbidden interval.
private def exclusionsPossible (forbidden : List (CountRule A)) (rev : List A)
    (rows : List (List A)) :=
  forbidden.all fun r =>
    let n := rev.countP r.test
    n + rows.countP (fun row => row.all r.test) < r.count.first ||
      r.count.last < n + rows.countP (fun row => row.any r.test)

private theorem exclusions_of_valid {forbidden : List (CountRule A)} {rev xs : List A}
    {rows : List (List A)} (picks : Picks rows xs)
    (pass : forbidden.all fun r => !r.accepts (rev ++ xs)) :
    exclusionsPossible forbidden rev rows := by
  apply List.all_eq_true.mpr
  intro r mem
  have ok := List.all_eq_true.mp pass r mem
  have bounds := count_bounds r.test picks
  simp only [CountRule.accepts,Bool.not_eq_true',decide_eq_false_iff_not,Interval.contains,
    List.countP_append] at ok
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  omega

private def counted (rules forbidden : List (CountRule A)) (rev : List A) (accept : List A → Bool)
    (xs : List A) :=
  (rules.all fun r => r.accepts (rev ++ xs)) &&
    (forbidden.all fun r => !r.accepts (rev ++ xs)) && accept xs

private def searchCounted (rules forbidden : List (CountRule A)) :
    Nat → List (List A) → List A → (List A → Bool) → Option (List A)
  | 0, _, rev, accept => if counted rules forbidden rev accept [] then some [] else none
  | _+1, [], _, _ => none
  | fuel+1, row :: rest, rev, accept =>
    if countsPossible rules rev (row :: rest) && exclusionsPossible forbidden rev (row :: rest) then
      row.findSome? fun x =>
        let next := rest.map (List.filter (compatible x))
        if next.any List.isEmpty then none
        else (searchCounted rules forbidden fuel next (x::rev) (fun xs => accept (x::xs))).map (x :: ·)
    else none

private theorem searchCounted_eq (rules forbidden : List (CountRule A)) (fuel : Nat)
    (rows : List (List A)) (rev : List A) (accept : List A → Bool) (len : rows.length = fuel) :
    searchCounted compatible rules forbidden fuel rows rev accept =
      solveWhere compatible rows (counted rules forbidden rev accept) := by
  induction fuel generalizing rows rev accept with
  | zero => simp at len; subst rows; simp [solveWhere,searchCounted,searchWhere]
  | succ fuel ih =>
    cases rows with
    | nil => contradiction
    | cons row rest =>
      simp at len
      rw [searchCounted]
      split
      · unfold solveWhere
        rw [List.length_cons,len,searchWhere]
        congr 1
        funext x
        dsimp only
        split
        · rfl
        · rw [ih _ _ _ (by simp [len])]
          have eq : counted rules forbidden (x::rev) (fun xs => accept (x::xs)) =
              (fun xs => counted rules forbidden rev accept (x::xs)) := by
            funext xs
            simp [counted,CountRule.accepts,List.countP_append,List.countP_cons,
              Nat.add_assoc]
          rw [eq,solveWhere,List.length_map,len]
      · rename_i impossible
        have spec := solveWhere_spec compatible (row :: rest) (counted rules forbidden rev accept)
        cases hit : solveWhere compatible (row :: rest) (counted rules forbidden rev accept) with
        | none => rfl
        | some xs =>
          rw [hit] at spec
          obtain ⟨required,excluded⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp spec.2).1
          exact (impossible (Bool.and_eq_true_iff.mpr ⟨possible_of_valid spec.1.1 required,
            exclusions_of_valid spec.1.1 excluded⟩)).elim

/-- Find the first compatible selection satisfying every required count
and avoiding every forbidden interval. Both endpoints are inclusive.
Check the final predicate on complete selections in input order. -/
def solveCountedExcept (rows : List (List A)) (required forbidden : List (CountRule A))
    (accept : List A → Bool := fun _ => true) :=
  searchCounted compatible required forbidden rows.length rows [] accept

theorem solveCountedExcept_eq (rows : List (List A)) (required forbidden : List (CountRule A))
    (accept : List A → Bool) :
    solveCountedExcept compatible rows required forbidden accept =
      solveWhere compatible rows (fun xs =>
        (required.all fun r => r.accepts xs) &&
        (forbidden.all fun r => !r.accepts xs) && accept xs) := by
  rw [solveCountedExcept,searchCounted_eq _ _ _ _ _ _ _ rfl]
  rfl

/-- Prune branches that cannot meet every count interval before checking the final predicate. -/
def solveCounted (rows : List (List A)) (rules : List (CountRule A))
    (accept : List A → Bool := fun _ => true) :=
  solveCountedExcept compatible rows rules [] accept

theorem solveCounted_eq (rows : List (List A)) (rules : List (CountRule A))
    (accept : List A → Bool) :
    solveCounted compatible rows rules accept =
      solveWhere compatible rows (fun xs => (rules.all fun r => r.accepts xs) && accept xs) := by
  simp [solveCounted,solveCountedExcept_eq]

section CountCosts

/-- Per-unit penalties on either side of a preferred count interval. -/
structure CountCost (A : Type) where
  rule : CountRule A
  shortage : Nat
  excess : Nat

def CountCost.penalty (p : CountCost A) (xs : List A) : Nat :=
  let n := xs.countP p.rule.test
  (p.rule.count.first - n) * p.shortage + (n - p.rule.count.last) * p.excess

def countCost (prefs : List (CountCost A)) (xs : List A) : Nat :=
  (prefs.map fun p => p.penalty xs).sum

private def CountCost.bound (p : CountCost A) (rev : List A) (rows : List (List A)) :=
  let n := rev.countP p.rule.test
  let low := n + rows.countP (fun row => row.all p.rule.test)
  let high := n + rows.countP (fun row => row.any p.rule.test)
  (p.rule.count.first - high) * p.shortage + (low - p.rule.count.last) * p.excess

private theorem bound_le (prefs : List (CountCost A)) (rev : List A)
    {rows : List (List A)} {xs : List A} (picks : Picks rows xs) :
    (prefs.map fun p => p.bound rev rows).sum ≤ countCost prefs (rev.reverse ++ xs) := by
  unfold countCost
  induction prefs with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    have bounds := count_bounds p.rule.test picks
    simp only [CountCost.bound,CountCost.penalty,List.countP_append,List.countP_reverse]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))

/-- Score complete assignments. The lower bound sees the chosen prefix in
reverse order and the remaining candidate rows after compatibility filtering. -/
structure Objective (A : Type) where
  score : List A → Nat
  bound : List A → List (List A) → Nat
  lower : ∀ rev {rows xs}, Picks rows xs → bound rev rows ≤ score (rev.reverse ++ xs)

/-- Score a whole assignment without assuming a nontrivial lower bound. -/
def Objective.ofScore (score : List A → Nat) : Objective A :=
  ⟨score,fun _ _ => 0,fun _ {_ _} _ => Nat.zero_le _⟩

def Objective.counts (prefs : List (CountCost A)) : Objective A :=
  ⟨countCost prefs,fun rev rows => (prefs.map fun p => p.bound rev rows).sum,
    fun rev {_ _} h => bound_le prefs rev h⟩

private def cheapestIn (cost : A → Nat) : List A → Nat
  | [] => 0
  | x::xs => xs.foldl (fun n a => min n (cost a)) (cost x)

private theorem cheapestIn_le (cost : A → Nat) (row : List A) (x : A) (mem : x ∈ row) :
    cheapestIn cost row ≤ cost x := by
  have aux (xs : List A) (n : Nat) (ok : n ≤ cost x ∨ x ∈ xs) :
      xs.foldl (fun m a => min m (cost a)) n ≤ cost x := by
    induction xs generalizing n with
    | nil => simpa using ok
    | cons a xs ih =>
      apply ih
      simp at ok
      rcases ok with h | rfl | h
      · exact Or.inl (Nat.le_trans (Nat.min_le_left _ _) h)
      · exact Or.inl (Nat.min_le_right _ _)
      · exact Or.inr h
  cases row with
  | nil => contradiction
  | cons y ys =>
    apply aux
    rcases List.mem_cons.mp mem with rfl | h
    · exact Or.inl (Nat.le_refl _)
    · exact Or.inr h

/-- Charge once per chosen occurrence. Each unfilled row contributes its
cheapest remaining option to the lower bound. -/
def Objective.additive (cost : A → Nat) : Objective A where
  score xs := (xs.map cost).sum
  bound rev rows := (rev.map cost).sum + (rows.map (cheapestIn cost)).sum
  lower := by
    intro rev rows xs picks
    simp only [List.map_append,List.sum_append,List.map_reverse,List.sum_reverse]
    apply Nat.add_le_add_left
    induction rows generalizing xs with
    | nil => simp
    | cons row rows ih =>
      cases xs with
      | nil => contradiction
      | cons x xs => exact Nat.add_le_add (cheapestIn_le cost row x picks.1) (ih picks.2)

/-- Combine independent charges on the same assignment. -/
def Objective.add (a b : Objective A) : Objective A :=
  ⟨fun xs => a.score xs + b.score xs,fun rev rows => a.bound rev rows + b.bound rev rows,
    fun rev {_ _} h => Nat.add_le_add (a.lower rev h) (b.lower rev h)⟩

/-- An inclusive cap on a separate measure of the same selection. -/
structure Limit (A : Type) where
  measure : Objective A
  maximum : Nat

private def withinBounds (limits : List (Limit A)) (rev : List A) (rows : List (List A)) :=
  limits.all fun b => b.measure.bound rev rows ≤ b.maximum

variable (required : List (CountRule A)) (limits : List (Limit A))
  (objective : Objective A) (accept : List A → Bool)

private def allowed (xs : List A) := (required.all fun r => r.accepts xs) &&
    ((limits.all fun b => b.measure.score xs ≤ b.maximum) && accept xs)

-- Compute the shared bound only once a solution exists. A better solution
-- from any sibling may make the rest of this row unnecessary.
private def scanRow (lower : Thunk Nat)
    (step : Option (List A × Nat) → A → Option (List A × Nat)) :
    List A → Option (List A × Nat) → Option (List A × Nat)
  | [], best => best
  | x :: row, best =>
    if best.any (fun p => p.2 ≤ lower.get) then best
    else scanRow lower step row (step best x)

private def explore : Nat → List (List A) → List A →
    Option (List A × Nat) → Option (List A × Nat)
  | _, [], rev, best =>
    let xs := rev.reverse
    if allowed required limits accept xs then
      let cost := objective.score xs
      if best.any (fun p => p.2 ≤ cost) then best else some (xs,cost)
    else best
  | 0, _ :: _, _, best => best
  | fuel+1, row :: rest, rev, best =>
    if countsPossible required rev (row :: rest) && withinBounds limits rev (row :: rest) then
      scanRow (Thunk.mk fun _ => objective.bound rev (row :: rest)) (fun acc x =>
        let next := rest.map (List.filter (compatible x))
        if next.any List.isEmpty then acc
        else explore fuel next (x :: rev) acc) row best
    else best

private def Candidate (rows : List (List A)) (rev ys : List A) : Prop :=
  ∃ xs, Valid compatible rows xs ∧ ys = rev.reverse ++ xs ∧ allowed required limits accept ys

private def Below (result : Option (List A × Nat)) (n : Nat) : Prop :=
  ∃ pair, result = some pair ∧ pair.2 ≤ n

private structure Improved (P : List A → Prop) (old result : Option (List A × Nat)) : Prop where
  source : result = old ∨ ∃ xs, result = some (xs,objective.score xs) ∧ P xs
  keep : ∀ n, Below old n → Below result n
  cover : ∀ xs, P xs → Below result (objective.score xs)

private theorem scanRow_improved (P : A → List A → Prop) (lower : Thunk Nat)
    (step : Option (List A × Nat) → A → Option (List A × Nat))
    (row : List A) (bound : ∀ x ∈ row, ∀ ys, P x ys → lower.get ≤ objective.score ys)
    (ok : ∀ acc x, Improved objective (P x) acc (step acc x))
    (best : Option (List A × Nat)) :
    Improved objective (fun ys => ∃ x ∈ row, P x ys) best (scanRow lower step row best) := by
  induction row generalizing best with
  | nil => exact ⟨Or.inl rfl,fun _ h => h,by simp⟩
  | cons x row ih =>
    rw [scanRow]
    split
    · rename_i stop
      refine ⟨Or.inl rfl,fun _ h => h,?_⟩
      rintro ys ⟨y,mem,pass⟩
      cases best <;> simp at stop
      exact ⟨_,rfl,Nat.le_trans stop (bound y mem _ pass)⟩
    have first := ok best x
    have rest := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy)) (step best x)
    refine ⟨?_,fun n h => rest.keep n (first.keep n h),?_⟩
    · rcases rest.source with eq | ⟨xs,eq,y,mem,pass⟩
      · rw [eq]
        rcases first.source with same | ⟨xs,hit,pass⟩
        · exact Or.inl same
        · exact Or.inr ⟨xs,hit,x,by simp,pass⟩
      · exact Or.inr ⟨xs,eq,y,List.mem_cons_of_mem _ mem,pass⟩
    · rintro ys ⟨y,mem,pass⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact rest.keep _ (first.cover _ pass)
      · exact rest.cover _ ⟨y,mem,pass⟩

private theorem explore_spec (fuel : Nat) (rows : List (List A)) (rev : List A)
    (best : Option (List A × Nat)) (len : rows.length = fuel) :
    Improved objective (Candidate compatible required limits accept rows rev) best
      (explore compatible required limits objective accept fuel rows rev best) := by
  induction fuel generalizing rows rev best with
  | zero =>
    simp at len
    subst rows
    have eq : Candidate compatible required limits accept [] rev =
        (fun ys => ys = rev.reverse ∧ allowed required limits accept ys) := by
      funext ys
      apply propext
      constructor
      · rintro ⟨xs,h,rfl,ok⟩
        cases xs with
        | nil => simpa using ok
        | cons => exact False.elim h.1
      · rintro ⟨rfl,ok⟩
        exact ⟨[],by simp [Valid,Picks],by simp,ok⟩
    rw [eq,explore]
    split
    · rename_i pass
      dsimp only
      split
      · rename_i stop
        refine ⟨Or.inl rfl,fun _ h => h,?_⟩
        rintro xs ⟨rfl,_⟩
        cases best <;> simp at stop
        exact ⟨_,rfl,stop⟩
      · rename_i better
        refine ⟨Or.inr ⟨_,rfl,rfl,pass⟩,?_,?_⟩
        · rintro n ⟨xs,rfl,le⟩
          simp at better
          exact ⟨_,rfl,by dsimp; omega⟩
        · rintro xs ⟨rfl,_⟩
          exact ⟨_,rfl,Nat.le_refl _⟩
    · rename_i fail
      exact ⟨Or.inl rfl,fun _ h => h,by rintro _ ⟨rfl,h⟩; contradiction⟩
  | succ fuel ih =>
    cases rows with
    | nil => simp at len
    | cons row rest =>
      rw [explore]
      split
      · let next := fun x => rest.map (List.filter (compatible x))
        have eq : Candidate compatible required limits accept (row :: rest) rev =
            (fun ys => ∃ x ∈ row, Candidate compatible required limits accept (next x) (x :: rev) ys) := by
          funext ys
          apply propext
          constructor
          · rintro ⟨xs,h,rfl,ok⟩
            cases xs with
            | nil => exact False.elim h.1
            | cons x xs =>
              obtain ⟨mem,tail⟩ := (valid_cons ..).mp h
              exact ⟨x,mem,xs,tail,by simp,ok⟩
          · rintro ⟨x,mem,xs,h,rfl,ok⟩
            exact ⟨x::xs,(valid_cons ..).mpr ⟨mem,h⟩,by simp,ok⟩
        rw [eq]
        apply scanRow_improved objective (fun x =>
          Candidate compatible required limits accept (next x) (x :: rev))
        · rintro x hx ys ⟨xs,h,rfl,_⟩
          have lower := objective.lower rev ((valid_cons compatible row rest x xs).mpr ⟨hx,h⟩).1
          simpa [Thunk.get] using lower
        intro acc x
        dsimp only
        split
        · rename_i empty
          refine ⟨Or.inl rfl,fun _ h => h,?_⟩
          rintro ys ⟨xs,h,_⟩
          have nonempty := valid_nonempty compatible h
          unfold next at nonempty
          simp [nonempty] at empty
        · exact ih _ _ _ (by simpa [next] using len)
      · rename_i no
        refine ⟨Or.inl rfl,fun _ h => h,?_⟩
        rintro ys ⟨xs,h,rfl,ok⟩
        have pass := (Bool.and_eq_true_iff.mp ok).1
        have possible := possible_of_valid (rev := rev) (rules := required) h.1 (by
          simpa [CountRule.accepts,List.countP_append] using pass)
        have affordable : withinBounds limits rev (row :: rest) := by
          have fits := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
          simp only [withinBounds,List.all_eq_true,decide_eq_true_eq] at fits ⊢
          exact fun b mem => Nat.le_trans (b.measure.lower rev h.1) (fits b mem)
        simp [possible,affordable] at no

/-- Minimize the objective while enforcing inclusive limits, required counts, pairwise
compatibility and the final predicate. Keep the first assignment on ties. -/
def minimizeWithin (rows : List (List A)) (required : List (CountRule A))
    (limits : List (Limit A)) (objective : Objective A) (accept : List A → Bool := fun _ => true) :
    Option (List A × Nat) :=
  explore compatible required limits objective accept rows.length rows [] none

theorem minimizeWithin_spec (rows : List (List A)) (required : List (CountRule A))
    (limits : List (Limit A)) (objective : Objective A) (accept : List A → Bool) :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs
    match minimizeWithin compatible rows required limits objective accept with
    | none => ∀ xs, ¬ fits xs
    | some (xs,total) =>
      fits xs ∧ total = objective.score xs ∧ ∀ ys, fits ys → total ≤ objective.score ys := by
  have spec := explore_spec compatible required limits objective accept rows.length rows [] none rfl
  have eq : Candidate compatible required limits accept rows [] =
      (fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs) := by
    funext xs
    simp [Candidate,allowed]
    grind
  rw [eq] at spec
  unfold minimizeWithin
  dsimp only
  cases h : explore compatible required limits objective accept rows.length rows [] none <;> rw [h] at spec
  · intro xs ok
    obtain ⟨_,bad,_⟩ := spec.cover xs ok
    contradiction
  · rename_i xs
    obtain impossible | ⟨ys,hit,ok⟩ := spec.source
    · contradiction
    cases hit
    refine ⟨ok,rfl,?_⟩
    intro ys good
    simpa [Below] using spec.cover ys good

/-- Minimize the objective while enforcing required counts, pairwise
compatibility and the final predicate. Keep the first assignment on ties. -/
def minimizeWith (rows : List (List A)) (required : List (CountRule A))
    (objective : Objective A) (accept : List A → Bool := fun _ => true) :
    Option (List A × Nat) :=
  minimizeWithin compatible rows required [] objective accept

theorem minimizeWith_spec (rows : List (List A)) (required : List (CountRule A))
    (objective : Objective A) (accept : List A → Bool) :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧ accept xs
    match minimizeWith compatible rows required objective accept with
    | none => ∀ xs, ¬ fits xs
    | some (xs,total) =>
      fits xs ∧ total = objective.score xs ∧ ∀ ys, fits ys → total ≤ objective.score ys := by
  have spec := minimizeWithin_spec compatible rows required [] objective accept
  unfold minimizeWith
  cases h : minimizeWithin compatible rows required [] objective accept <;>
    rw [h] at spec <;> simpa using spec

/-- Minimize per-unit count penalties while enforcing required counts, pairwise
compatibility and the final predicate. Keep the first assignment on ties. -/
def balanceCounts (rows : List (List A)) (required : List (CountRule A))
    (prefs : List (CountCost A)) (accept : List A → Bool := fun _ => true) :
    Option (List A × Nat) :=
  minimizeWith compatible rows required (.counts prefs) accept

theorem balanceCounts_spec (rows : List (List A)) (required : List (CountRule A))
    (prefs : List (CountCost A)) (accept : List A → Bool) :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧ accept xs
    match balanceCounts compatible rows required prefs accept with
    | none => ∀ xs, ¬ fits xs
    | some (xs,total) =>
      fits xs ∧ total = countCost prefs xs ∧ ∀ ys, fits ys → total ≤ countCost prefs ys := by
  exact minimizeWith_spec compatible rows required (.counts prefs) accept

end CountCosts

section Alternatives
variable {K : Type} [DecidableEq K] (key : A → K) (rows : List (List A)) (i : Nat)
  (required : List (CountRule A)) (limits : List (Limit A)) (objective : Objective A)
  (accept : List A → Bool)

private def searchAtCost (cost j : Nat) (p : A → Bool) :=
  (minimizeWithin compatible (rows.modify j (List.filter p)) required
    (⟨objective,cost⟩ :: limits) (.ofScore fun _ => 0) accept).map Prod.fst

private def Optimal (xs : List A) :=
  let fits := fun ys => Valid compatible rows ys ∧ (∀ r ∈ required, r.accepts ys) ∧
    (∀ b ∈ limits, b.measure.score ys ≤ b.maximum) ∧ accept ys
  fits xs ∧ ∀ ys, fits ys → objective.score xs ≤ objective.score ys

private theorem searchAtCost_spec {xs : List A}
    (first : Optimal compatible rows required limits objective accept xs)
    (j : Nat) (lt : j < rows.length) (p : A → Bool) :
    let optimal := Optimal compatible rows required limits objective accept
    match searchAtCost compatible rows required limits objective accept (objective.score xs) j p with
    | none => ∀ ys, optimal ys → ∀ y, ys[j]? = some y → ¬ p y
    | some ys => optimal ys ∧ ∃ y, ys[j]? = some y ∧ p y := by
  obtain ⟨ok,best⟩ := first
  intro optimal
  unfold searchAtCost
  let cap : Limit A := ⟨objective,objective.score xs⟩
  let zero : Objective A := .ofScore fun _ => 0
  have check := minimizeWithin_spec compatible (rows.modify j (List.filter p)) required
    (cap :: limits) zero accept
  cases eq : minimizeWithin compatible (rows.modify j (List.filter p)) required
      (cap :: limits) zero accept with
  | none =>
    rw [eq] at check
    intro ys valid y atY pass
    obtain ⟨⟨⟨picks,pairs⟩,counts,bounds,yes⟩,minCost⟩ := valid
    apply check ys
    exact ⟨⟨(picks_modify _ _ _ _ lt).mpr ⟨picks,y,atY,pass⟩,pairs⟩,counts,
      List.forall_mem_cons.mpr ⟨minCost xs ok,bounds⟩,yes⟩
  | some found =>
    obtain ⟨ys,n⟩ := found
    rw [eq] at check
    obtain ⟨⟨picks,pairs⟩,counts,bounds,yes⟩ := check.1
    obtain ⟨base,changed⟩ := (picks_modify _ _ _ _ lt).mp picks
    obtain ⟨within,rest⟩ := List.forall_mem_cons.mp bounds
    exact ⟨⟨⟨⟨base,pairs⟩,counts,rest,yes⟩,fun zs hz =>
      Nat.le_trans within (best zs hz)⟩,changed⟩

private def supported (cost j : Nat) (row : List A) (first : A) :=
  (row.map key).eraseDups.filter fun k =>
    k == key first || (searchAtCost compatible rows required limits objective accept cost j
      (fun y => key y == k)).isSome

private theorem mem_supported {xs : List A}
    (best : Optimal compatible rows required limits objective accept xs)
    (j : Nat) (lt : j < rows.length) (k : K) :
    k ∈ supported compatible key rows required limits objective accept (objective.score xs)
      j rows[j] (xs[j]'(by rwa [best.1.1.1.length_eq])) ↔
    ∃ ys, Optimal compatible rows required limits objective accept ys ∧
      (ys.map key)[j]? = some k := by
  have hj : j < xs.length := by rwa [best.1.1.1.length_eq]
  let p := fun y => key y == k
  have check := searchAtCost_spec compatible rows required limits objective accept best j lt p
  simp only [supported,List.mem_filter,List.mem_eraseDups,List.mem_map,Bool.or_eq_true,
    beq_iff_eq,List.getElem?_map,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,same | other⟩
    · exact ⟨xs,best,_,List.getElem?_eq_getElem hj,same.symm⟩
    · obtain ⟨ys,found⟩ := Option.isSome_iff_exists.mp other
      unfold p at check
      rw [found] at check
      obtain ⟨valid,y,atY,h⟩ := check
      exact ⟨ys,valid,y,atY,beq_iff_eq.mp h⟩
  · rintro ⟨ys,valid,y,atY,e⟩
    obtain ⟨row,atRow,mem⟩ := valid.1.1.1.at_index atY
    rw [List.getElem?_eq_getElem lt] at atRow
    cases atRow
    refine ⟨⟨y,mem,e⟩,Or.inr ?_⟩
    cases h : searchAtCost compatible rows required limits objective accept (objective.score xs) j p with
    | none =>
      rw [h] at check
      exact (check ys valid y atY (beq_iff_eq.mpr e)).elim
    | some => rfl

/-- Return the minimum total and all keys that occur in a minimum-cost
assignment at each row. Choices from different rows need not coexist. -/
def optimalSupport (accept : List A → Bool := fun _ => true) : Option (Nat × List (List K)) :=
  (minimizeWithin compatible rows required limits objective accept).map fun (xs,n) =>
    (n,(rows.zip xs).zipIdx.map fun ((row,x),j) =>
      supported compatible key rows required limits objective accept n j row x)

theorem optimalSupport_spec :
    let fits := fun ys => Valid compatible rows ys ∧ (∀ r ∈ required, r.accepts ys) ∧
      (∀ b ∈ limits, b.measure.score ys ≤ b.maximum) ∧ accept ys
    match optimalSupport compatible key rows required limits objective accept with
    | none => ∀ ys, ¬ fits ys
    | some (n,choices) =>
      (∃ xs, fits xs ∧ objective.score xs = n) ∧ (∀ ys, fits ys → n ≤ objective.score ys) ∧
      choices.length = rows.length ∧ ∀ j (hj : j < choices.length) k,
        k ∈ choices[j] ↔ ∃ ys, fits ys ∧ objective.score ys = n ∧ (ys.map key)[j]? = some k := by
  intro fits
  have spec := minimizeWithin_spec compatible rows required limits objective accept
  unfold optimalSupport
  cases h : minimizeWithin compatible rows required limits objective accept with
  | none => rw [h] at spec; exact spec
  | some pair =>
    obtain ⟨xs,n⟩ := pair
    rw [h] at spec
    obtain ⟨ok,rfl,best⟩ := spec
    have len := ok.1.1.length_eq
    refine ⟨⟨xs,ok,rfl⟩,best,by simp [len],?_⟩
    intro j hj k
    have lt : j < rows.length := by simpa [len] using hj
    simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_zip,Nat.zero_add]
    rw [mem_supported compatible key rows required limits objective accept (xs := xs) ⟨ok,best⟩ j lt k]
    constructor
    · rintro ⟨ys,⟨valid,least⟩,hit⟩
      exact ⟨ys,valid,Nat.le_antisymm (least xs ok) (best ys valid),hit⟩
    · rintro ⟨ys,valid,eq,hit⟩
      exact ⟨ys,⟨valid,fun zs hz => eq ▸ best zs hz⟩,hit⟩

/-- Compare minimum-cost assignments by their keys in row order. A second
solution, when present, has the same cost and differs at one or more rows. -/
def classifyMinimumBy (accept : List A → Bool := fun _ => true) : Multiplicity A :=
  match minimizeWithin compatible rows required limits objective accept with
  | none => .impossible
  | some (xs,cost) =>
    Multiplicity.fromFirst key xs (searchAtCost compatible rows required limits objective accept cost)

theorem classifyMinimumBy_sound :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs
    let optimal := fun xs => fits xs ∧ ∀ ys, fits ys → objective.score xs ≤ objective.score ys
    Multiplicity.Spec key optimal
      (classifyMinimumBy compatible key rows required limits objective accept) := by
  intro fits optimal
  have spec := minimizeWithin_spec compatible rows required limits objective accept
  unfold classifyMinimumBy
  cases h : minimizeWithin compatible rows required limits objective accept with
  | none =>
    rw [h] at spec
    exact fun xs ok => spec xs ok.1
  | some result =>
    obtain ⟨xs,cost⟩ := result
    rw [h] at spec
    obtain ⟨ok,rfl,best⟩ := spec
    apply Multiplicity.fromFirst_spec key optimal _ _ ⟨ok,best⟩
      (fun _ h => h.1.1.1.length_eq.trans ok.1.1.length_eq.symm)
    intro j hj p
    exact searchAtCost_spec compatible rows required limits objective accept
      (xs := xs) ⟨ok,best⟩ j (by rwa [← ok.1.1.length_eq]) p

theorem classifyMinimumBy_impossible_iff :
    classifyMinimumBy compatible key rows required limits objective accept = .impossible ↔
      ∀ xs, Valid compatible rows xs → (∀ r ∈ required, r.accepts xs) →
        (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) → ¬ accept xs := by
  have spec := minimizeWithin_spec compatible rows required limits objective accept
  unfold classifyMinimumBy
  cases h : minimizeWithin compatible rows required limits objective accept with
  | none =>
    rw [h] at spec
    exact iff_of_true rfl (fun xs v c l a => spec xs ⟨v,c,l,a⟩)
  | some pair =>
    obtain ⟨xs,n⟩ := pair
    rw [h] at spec
    obtain ⟨v,c,l,a⟩ := spec.1
    apply iff_of_false _ (fun no => no xs v c l a)
    simp only [Multiplicity.fromFirst]
    split <;> simp

private def alternatives {B : Type} (project : K → List A × Nat → B) : List B :=
  (((rows[i]?.getD []).map key).eraseDups).filterMap fun k =>
    (minimizeWithin compatible (rows.modify i (List.filter fun x => key x == k))
      required limits objective accept).map (project k)

/-- Keep the first minimum-cost assignment for each feasible key at row i. -/
def solutionsByKey (accept : List A → Bool := fun _ => true) : List (K × List A × Nat) :=
  alternatives compatible key rows i required limits objective accept Prod.mk

/-- Minimum whole-assignment cost for each feasible key at a zero-based row.
Keep first occurrence order. An absent row or infeasible input gives no entries. -/
def minimumByKey (accept : List A → Bool := fun _ => true) : List (K × Nat) :=
  alternatives compatible key rows i required limits objective accept fun k r => (k,r.2)

theorem solutionsByKey_costs :
    (solutionsByKey compatible key rows i required limits objective accept).map
      (fun r => (r.1,r.2.2)) = minimumByKey compatible key rows i required limits objective accept := by
  simp only [solutionsByKey,minimumByKey,alternatives,List.map_filterMap,Option.map_map]
  rfl

theorem mem_minimumByKey (k : K) (n : Nat) :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs ∧ (xs.map key)[i]? = some k
    (k,n) ∈ minimumByKey compatible key rows i required limits objective accept ↔
      (∃ xs, fits xs ∧ n = objective.score xs) ∧ ∀ ys, fits ys → n ≤ objective.score ys := by
  dsimp only
  let test := fun x => key x == k
  let result := minimizeWithin compatible (rows.modify i (List.filter test))
    required limits objective accept
  have member : (k,n) ∈ minimumByKey compatible key rows i required limits objective accept ↔
      (∃ x ∈ rows[i]?.getD [], key x = k) ∧ ∃ xs, result = some (xs,n) := by
    simp only [minimumByKey,alternatives,List.mem_filterMap,List.mem_eraseDups,List.mem_map,
      Option.map_eq_some_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,h,⟨xs,m⟩,hit,rfl,rfl⟩
      exact ⟨h,xs,hit⟩
    · rintro ⟨h,xs,hit⟩
      exact ⟨k,h,(xs,n),hit,rfl,rfl⟩
  rw [member]
  by_cases lt : i < rows.length
  · have spec := minimizeWithin_spec compatible (rows.modify i (List.filter test))
      required limits objective accept
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs ∧ (xs.map key)[i]? = some k
    have eq (xs : List A) :
        (Valid compatible (rows.modify i (List.filter test)) xs ∧
          (∀ r ∈ required, r.accepts xs) ∧
          (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs) ↔ fits xs := by
      simp only [fits,Valid,picks_modify _ _ _ _ lt,test,beq_iff_eq,List.getElem?_map,
        Option.map_eq_some_iff]
      grind
    have present {xs} (h : fits xs) : ∃ x ∈ rows[i]?.getD [], key x = k := by
      obtain ⟨x,atX,hk⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ h.2.2.2.2)
      obtain ⟨_,hit,mem⟩ := h.1.1.at_index atX
      exact ⟨x,by simpa [hit] using mem,hk⟩
    dsimp only at spec
    cases h : result with
    | none =>
      unfold result at h
      rw [h] at spec
      constructor
      · rintro ⟨_,_,bad⟩; contradiction
      · rintro ⟨⟨xs,ok,_⟩,_⟩
        exact (spec xs ((eq xs).mpr ok)).elim
    | some pair =>
      obtain ⟨xs,m⟩ := pair
      unfold result at h
      rw [h] at spec
      obtain ⟨ok,cost,best⟩ := spec
      have valid := (eq xs).mp ok
      constructor
      · rintro ⟨_,ys,hit⟩
        cases hit
        exact ⟨⟨_,valid,cost⟩,fun zs hz => best zs ((eq zs).mpr hz)⟩
      · rintro ⟨⟨ys,hy,rfl⟩,least⟩
        have same := Nat.le_antisymm (best ys ((eq ys).mpr hy)) (cost ▸ least xs valid)
        exact ⟨present valid,xs,by rw [same]⟩
  · have missing : rows[i]? = none := List.getElem?_eq_none (by omega)
    have absent (xs : List A) (ok : Valid compatible rows xs) : (xs.map key)[i]? = none :=
      List.getElem?_eq_none (by rw [List.length_map,ok.1.length_eq]; omega)
    constructor
    · simp [missing]
    · rintro ⟨⟨xs,ok,_⟩,_⟩
      exact (by simpa [absent xs ok.1] using ok.2.2.2.2 : False).elim

theorem solutionsByKey_sound {k : K} {xs : List A} {n : Nat}
    (hit : (k,xs,n) ∈ solutionsByKey compatible key rows i required limits objective accept) :
    Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs ∧
      (xs.map key)[i]? = some k ∧ n = objective.score xs ∧
      ∀ ys, Valid compatible rows ys → (∀ r ∈ required, r.accepts ys) →
        (∀ b ∈ limits, b.measure.score ys ≤ b.maximum) → accept ys →
        (ys.map key)[i]? = some k → n ≤ objective.score ys := by
  have cost : (k,n) ∈ minimumByKey compatible key rows i required limits objective accept := by
    rw [← solutionsByKey_costs]
    exact List.mem_map.mpr ⟨_,hit,rfl⟩
  have best := (mem_minimumByKey compatible key rows i required limits objective accept k n).mp cost
  obtain ⟨_,mem,eq⟩ := List.mem_filterMap.mp hit
  obtain ⟨pair,found,same⟩ := Option.map_eq_some_iff.mp eq
  cases same
  have lt : i < rows.length := by
    apply Nat.lt_of_not_ge
    intro h
    simp [List.getElem?_eq_none h] at mem
  have spec := minimizeWithin_spec compatible
    (rows.modify i (List.filter fun x => key x == k)) required limits objective accept
  rw [found] at spec
  obtain ⟨⟨⟨picks,pairs⟩,counts,bounds,ok⟩,score,_⟩ := spec
  obtain ⟨base,x,hx,hk⟩ := (picks_modify _ _ _ _ lt).mp picks
  exact ⟨⟨base,pairs⟩,counts,bounds,ok,by simp [hx,beq_iff_eq.mp hk],score,
    fun ys fit c b a pos => best.2 ys ⟨fit,c,b,a,pos⟩⟩

/-- Keep every key tied for the least cost in a price list, in input order. -/
def cheapestKeys (costs : List (K × Nat)) : List K :=
  match (costs.map Prod.snd).min? with
  | none => []
  | some n => (costs.filter (fun p => p.2 == n)).map Prod.fst

omit [DecidableEq K] in
theorem mem_cheapestKeys (costs : List (K × Nat)) (k : K) :
    k ∈ cheapestKeys costs ↔ ∃ n, (k,n) ∈ costs ∧ ∀ p ∈ costs, n ≤ p.2 := by
  unfold cheapestKeys
  cases h : (costs.map Prod.snd).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp h
    simp [List.map_eq_nil_iff.mp empty]
  | some n =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
    simp only [List.mem_map,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨⟨x,m⟩,⟨hx,rfl⟩,rfl⟩
      exact ⟨_,hx,fun q hq => least _ (List.mem_map_of_mem hq)⟩
    · rintro ⟨m,hm,le⟩
      have mn := le p hp
      have nm : n ≤ m := least _ (List.mem_map.mpr ⟨(k,m),hm,rfl⟩)
      exact ⟨(k,m),⟨hm,by dsimp; omega⟩,rfl⟩

end Alternatives

end Gamelib.Assignment
