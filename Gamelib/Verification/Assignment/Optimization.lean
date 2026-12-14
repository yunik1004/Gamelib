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

private def counted (rules : List (CountRule A)) (rev : List A) (accept : List A → Bool)
    (xs : List A) :=
  (rules.all fun r => r.accepts (rev ++ xs)) && accept xs

private def searchCounted (rules : List (CountRule A)) :
    Nat → List (List A) → List A → (List A → Bool) → Option (List A)
  | 0, _, rev, accept => if counted rules rev accept [] then some [] else none
  | _+1, [], _, _ => none
  | fuel+1, row :: rest, rev, accept =>
    if countsPossible rules rev (row :: rest) then
      row.findSome? fun x =>
        let next := rest.map (List.filter (compatible x))
        if next.any List.isEmpty then none
        else (searchCounted rules fuel next (x::rev) (fun xs => accept (x::xs))).map (x :: ·)
    else none

private theorem searchCounted_eq (rules : List (CountRule A)) (fuel : Nat)
    (rows : List (List A)) (rev : List A) (accept : List A → Bool) (len : rows.length = fuel) :
    searchCounted compatible rules fuel rows rev accept =
      solveWhere compatible rows (counted rules rev accept) := by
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
          have eq : counted rules (x::rev) (fun xs => accept (x::xs)) =
              (fun xs => counted rules rev accept (x::xs)) := by
            funext xs
            simp [counted,CountRule.accepts,List.countP_append,List.countP_cons,
              Nat.add_assoc]
          rw [eq,solveWhere,List.length_map,len]
      · rename_i impossible
        have spec := solveWhere_spec compatible (row :: rest) (counted rules rev accept)
        cases hit : solveWhere compatible (row :: rest) (counted rules rev accept) with
        | none => rfl
        | some xs =>
          rw [hit] at spec
          exact (impossible (possible_of_valid spec.1.1 (Bool.and_eq_true_iff.mp spec.2).1)).elim

/-- Prune branches that cannot meet every count interval before checking the final predicate. -/
def solveCounted (rows : List (List A)) (rules : List (CountRule A))
    (accept : List A → Bool := fun _ => true) :=
  searchCounted compatible rules rows.length rows [] accept

theorem solveCounted_eq (rows : List (List A)) (rules : List (CountRule A))
    (accept : List A → Bool) :
    solveCounted compatible rows rules accept =
      solveWhere compatible rows (fun xs => (rules.all fun r => r.accepts xs) && accept xs) := by
  rw [solveCounted,searchCounted_eq _ _ _ _ _ _ rfl]
  rfl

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

private def explore : Nat → List (List A) → List A → Option (List A) → Option (List A)
  | _, [], rev, best =>
    let xs := rev.reverse
    if allowed required limits accept xs && !(best.any fun ys => objective.score ys ≤ objective.score xs)
      then some xs else best
  | 0, _ :: _, _, best => best
  | fuel+1, row :: rest, rev, best =>
    if countsPossible required rev (row :: rest) && withinBounds limits rev (row :: rest) &&
        !(best.any fun ys => objective.score ys ≤
          objective.bound rev (row :: rest)) then
      row.foldl (fun acc x =>
        let next := rest.map (List.filter (compatible x))
        if next.any List.isEmpty then acc
        else explore fuel next (x :: rev) acc) best
    else best

private def Candidate (rows : List (List A)) (rev ys : List A) : Prop :=
  ∃ xs, Valid compatible rows xs ∧ ys = rev.reverse ++ xs ∧ allowed required limits accept ys

private def Below (result : Option (List A)) (n : Nat) : Prop :=
  ∃ xs, result = some xs ∧ objective.score xs ≤ n

private structure Improved (P : List A → Prop) (old result : Option (List A)) : Prop where
  source : result = old ∨ ∃ xs, result = some xs ∧ P xs
  keep : ∀ n, Below objective old n → Below objective result n
  cover : ∀ xs, P xs → Below objective result (objective.score xs)

private theorem fold_improved (P : A → List A → Prop)
    (step : Option (List A) → A → Option (List A))
    (ok : ∀ acc x, Improved objective (P x) acc (step acc x))
    (row : List A) (best : Option (List A)) :
    Improved objective (fun ys => ∃ x ∈ row, P x ys) best (row.foldl step best) := by
  induction row generalizing best with
  | nil => exact ⟨Or.inl rfl,fun _ h => h,by simp⟩
  | cons x row ih =>
    have first := ok best x
    have rest := ih (step best x)
    refine ⟨?_,fun n h => rest.keep n (first.keep n h),?_⟩
    · rcases rest.source with eq | ⟨xs,eq,y,mem,pass⟩
      · rw [List.foldl_cons,eq]
        rcases first.source with same | ⟨xs,hit,pass⟩
        · exact Or.inl same
        · exact Or.inr ⟨xs,hit,x,by simp,pass⟩
      · exact Or.inr ⟨xs,eq,y,List.mem_cons_of_mem _ mem,pass⟩
    · rintro ys ⟨y,mem,pass⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact rest.keep _ (first.cover _ pass)
      · exact rest.cover _ ⟨y,mem,pass⟩

private theorem explore_spec (fuel : Nat) (rows : List (List A)) (rev : List A)
    (best : Option (List A)) (len : rows.length = fuel) :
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
    · rename_i yes
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at yes
      refine ⟨Or.inr ⟨_,rfl,rfl,yes.1⟩,?_,?_⟩
      · rintro n ⟨xs,rfl,le⟩
        simp at yes
        exact ⟨_,rfl,by omega⟩
      · rintro xs ⟨rfl,_⟩
        exact ⟨_,rfl,Nat.le_refl _⟩
    · rename_i no
      refine ⟨Or.inl rfl,fun _ h => h,?_⟩
      rintro xs ⟨rfl,pass⟩
      cases best <;> simp [Below,pass] at no ⊢
      exact no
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
        apply fold_improved objective (fun x =>
          Candidate compatible required limits accept (next x) (x :: rev))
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
        have lower := objective.lower rev h.1
        have affordable : withinBounds limits rev (row :: rest) := by
          have fits := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
          simp only [withinBounds,List.all_eq_true,decide_eq_true_eq] at fits ⊢
          exact fun b mem => Nat.le_trans (b.measure.lower rev h.1) (fits b mem)
        cases best <;> simp [possible,affordable] at no
        exact ⟨_,rfl,Nat.le_trans no lower⟩

/-- Minimize the objective while enforcing inclusive limits, required counts, pairwise
compatibility and the final predicate. Keep the first assignment on ties. -/
def minimizeWithin (rows : List (List A)) (required : List (CountRule A))
    (limits : List (Limit A)) (objective : Objective A) (accept : List A → Bool := fun _ => true) :
    Option (List A × Nat) :=
  (explore compatible required limits objective accept rows.length rows [] none).map fun xs =>
    (xs,objective.score xs)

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

end Gamelib.Assignment
