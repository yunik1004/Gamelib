import Gamelib.Core.Threshold

namespace Gamelib.Inquiry

/-- A player may choose the next question after seeing the previous reply. -/
inductive Tree (Q R H : Type) where
  | guess (value : H)
  | ask (question : Q) (branches : List (R × Tree Q R H))
  deriving Repr

variable {S Q R H : Type} [DecidableEq R]
variable (reply : Q → S → R) (secret : S → H) (questions : List Q)

/-- Follow one scenario. Reject unavailable questions, missing branches and
questions beyond the budget. A guess costs no questions. -/
def run [DecidableEq Q] (s : S) : Nat → Tree Q R H → Option H
  | _, .guess h => some h
  | 0, .ask _ _ => none
  | n+1, .ask q branches =>
    if q ∈ questions then (branches.lookup (reply q s)).bind (run s n) else none

/-- A nonempty set of scenarios must all lead to their own correct answer. -/
def Solves [DecidableEq Q] (cases : List S) (budget : Nat) (tree : Tree Q R H) : Prop :=
  cases ≠ [] ∧ ∀ s ∈ cases, run reply questions s budget tree = some (secret s)

variable (cost : Q → Nat)

/-- Charge each question before following the reply. The depth bound also
limits free questions. -/
def runWith [DecidableEq Q] (s : S) : Nat → Nat → Tree Q R H → Option H
  | _, _, .guess h => some h
  | 0, _, .ask _ _ => none
  | n+1, money, .ask q bs =>
    if q ∈ questions ∧ cost q ≤ money then
      (bs.lookup (reply q s)).bind (runWith s n (money - cost q))
    else none

def SolvesWith [DecidableEq Q] (cases : List S) (depth money : Nat) (tree : Tree Q R H) : Prop :=
  cases ≠ [] ∧ ∀ s ∈ cases, runWith reply questions cost s depth money tree = some (secret s)

private def maxCost := ((questions.map cost).max?).getD 0

omit [DecidableEq R] in
private theorem cost_le {q : Q} (mem : q ∈ questions) : cost q ≤ maxCost questions cost := by
  have hit := List.mem_map_of_mem (f := cost) mem
  unfold maxCost
  cases h : (questions.map cost).max? with
  | none => rw [List.max?_eq_none_iff.mp h] at hit; contradiction
  | some v => exact (List.max?_eq_some_iff.mp h).2 _ hit

private def collect {B : Type} (f : R → Option B) : List R → Option (List (R × B))
  | [] => some []
  | r :: rs => do
    let b ← f r
    let rest ← collect f rs
    return (r,b) :: rest

private theorem collect_ok {B : Type} {f : R → Option B} {rs : List R} {bs : List (R × B)}
    (hit : collect f rs = some bs) {r : R} (mem : r ∈ rs) :
    ∃ b, f r = some b ∧ bs.lookup r = some b := by
  induction rs generalizing bs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [collect,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨b,h,rest,tail,rfl⟩ := hit
    by_cases same : r = x
    · subst x; exact ⟨b,h,List.lookup_cons_self⟩
    · obtain ⟨v,ok,found⟩ := ih tail ((List.mem_cons.mp mem).resolve_left same)
      exact ⟨v,ok,by simp [List.lookup_cons,show (r == x) = false by simp [same],found]⟩

omit [DecidableEq R] in
private theorem collect_all {B : Type} (f : R → Option B) (rs : List R)
    (ok : ∀ r ∈ rs, (f r).isSome) : (collect f rs).isSome := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (ok x (by simp))
    obtain ⟨bs,tail⟩ := Option.isSome_iff_exists.mp (ih (fun r m => ok r (.tail _ m)))
    rw [collect,h,tail]
    rfl

private def branch (cases : List S) (q : Q) (r : R) :=
  cases.filter fun s => reply q s == r

variable [DecidableEq H]

/-- Search in question order, skipping questions that have only one possible reply. -/
private def search : Nat → Nat → List S → Option (Tree Q R H)
  | _, _, [] => none
  | budget, money, s :: rest =>
    let cases := s :: rest
    if cases.all (fun x => secret x == secret s) then some (.guess (secret s)) else
    match budget with
    | 0 => none
    | n+1 =>
      questions.findSome? fun q =>
        if money < cost q then none else
        if cases.all (fun x => reply q x == reply q s) then none else
        let answers := (cases.map (reply q)).eraseDups
        (collect (fun r => search n (money - cost q) (branch reply cases q r)) answers).map (.ask q)

/-- Find two scenarios with distinct secrets and identical replies to the entire
menu. Split the scenarios once per question, without trying question orders. -/
def ambiguity? : List Q → List S → Option (S × S)
  | _, [] => none
  | [], s :: rest => (rest.find? (fun x => secret x != secret s)).map (s,·)
  | q :: qs, s :: rest =>
    let cases := s :: rest
    if cases.all (fun x => secret x == secret s) then none else
    ((cases.map (reply q)).eraseDups).findSome? fun r =>
      ambiguity? qs (branch reply cases q r)

theorem ambiguity_some {menu : List Q} {cases : List S} {x y : S}
    (hit : ambiguity? reply secret menu cases = some (x,y)) :
    x ∈ cases ∧ y ∈ cases ∧ secret x ≠ secret y ∧ ∀ q ∈ menu, reply q x = reply q y := by
  induction menu generalizing cases with
  | nil =>
    cases cases with
    | nil => contradiction
    | cons s rest =>
      rw [ambiguity?] at hit
      obtain ⟨t,found,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      have diff := List.find?_some found
      exact ⟨by simp,.tail _ (List.mem_of_find?_eq_some found),by simpa [ne_comm] using diff,by simp⟩
  | cons q qs ih =>
    cases cases with
    | nil => simp [ambiguity?] at hit
    | cons s rest =>
      rw [ambiguity?] at hit
      split at hit
      · contradiction
      obtain ⟨_,r,_,_,bad,_⟩ := List.findSome?_eq_some_iff.mp hit
      obtain ⟨left,right,diff,same⟩ := ih bad
      obtain ⟨hx,h⟩ := List.mem_filter.mp left
      obtain ⟨hy,k⟩ := List.mem_filter.mp right
      refine ⟨hx,hy,diff,?_⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact (beq_iff_eq.mp h).trans (beq_iff_eq.mp k).symm
      · exact same a tail

-- Count the scenarios outside the largest class of equal values.
private def outside {A : Type} [DecidableEq A] (f : S → A) (xs : List S) :=
  (((xs.map f).eraseDups.map fun a => xs.countP (fun s => f s != a)).min?).getD 0

private def strength (cases : List S) :=
  ((questions.map fun q => outside (reply q) cases).max?).getD 0

/-- Lower bound from the biggest reply class of each question. A result of
zero gives no lower bound when all questions are constant. -/
def depthBound (cases : List S) : Nat :=
  let best := strength reply questions cases
  (outside secret cases + best - 1) / best

private def leastPrice := ((questions.map cost).min?).getD 0

section Counts
variable {A : Type} [DecidableEq A] (f : S → A)

private theorem outside_attained {xs : List S} (ne : xs ≠ []) :
    ∃ v ∈ xs.map f, outside f xs = xs.countP (fun s => f s != v) := by
  unfold outside
  cases h : ((xs.map f).eraseDups.map fun a => xs.countP (fun s => f s != a)).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp h
    obtain ⟨s,mem⟩ := List.exists_mem_of_ne_nil xs ne
    have inside := List.mem_eraseDups.mpr (List.mem_map_of_mem (f := f) mem)
    rw [List.map_eq_nil_iff.mp empty] at inside
    contradiction
  | some n =>
    obtain ⟨v,mem,eq⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp h).1
    exact ⟨v,List.mem_eraseDups.mp mem,eq.symm⟩

private theorem outside_le (xs : List S) (v : A) :
    outside f xs ≤ xs.countP (fun s => f s != v) := by
  by_cases mem : v ∈ xs.map f
  · unfold outside
    cases h : ((xs.map f).eraseDups.map fun a => xs.countP (fun s => f s != a)).min? with
    | none => exact Nat.zero_le _
    | some n => exact (List.min?_eq_some_iff.mp h).2 _ (List.mem_map_of_mem (List.mem_eraseDups.mpr mem))
  · have all : xs.filter (fun s => f s != v) = xs := by
      apply List.filter_eq_self.mpr
      intro s hs
      simp only [bne_iff_ne]
      exact fun eq => mem (List.mem_map.mpr ⟨s,hs,eq⟩)
    rw [List.countP_eq_length_filter,all]
    by_cases empty : xs = []
    · subst xs; exact Nat.le_refl 0
    obtain ⟨_,_,eq⟩ := outside_attained f empty
    rw [eq]
    exact List.countP_le_length

private theorem outside_mono {xs ys : List S} (sub : xs.Sublist ys) :
    outside f xs ≤ outside f ys := by
  by_cases ne : ys = []
  · subst ys; simp at sub; subst xs; exact Nat.le_refl _
  obtain ⟨v,_,eq⟩ := outside_attained f ne
  rw [eq]
  exact Nat.le_trans (outside_le f xs v) sub.countP_le

private theorem split_count (xs : List S) (v : A) (p : S → Bool) :
    xs.countP p ≤ (xs.filter fun s => f s == v).countP p + xs.countP (fun s => f s != v) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases same : f x = v <;> simp [List.countP_cons,same] <;> split <;> omega

end Counts

/-- Lower bounds on question count and spending using only individually
affordable questions. The spending bound uses the cheapest such question. -/
def budgetBound (cases : List S) (money : Nat) : Nat × Nat :=
  let menu := questions.filter fun q => cost q ≤ money
  let depth := depthBound reply secret menu cases
  (depth,depth * leastPrice menu cost)

/-- Reject ambiguous menus and insufficient budgets before searching. -/
def solveWith (depth money : Nat) (cases : List S) : Option (Tree Q R H) :=
  if (ambiguity? reply secret (questions.filter fun q => cost q ≤ money) cases).isSome then none
  else
    let bound := budgetBound reply secret questions cost cases money
    if depth < bound.1 ∨ money < bound.2 then none
    else search reply secret questions cost depth money cases

variable [DecidableEq Q]

private theorem search_sound {n money : Nat} {cases : List S} {tree : Tree Q R H}
    (hit : search reply secret questions cost n money cases = some tree) :
    SolvesWith reply secret questions cost cases n money tree := by
  induction n generalizing cases tree money with
  | zero | succ n ih =>
    cases cases with
    | nil => simp [search] at hit
    | cons s rest =>
      refine ⟨by simp,?_⟩
      rw [search] at hit
      split at hit
      · rename_i all
        cases hit
        intro x m
        simpa [runWith] using (beq_iff_eq.mp (List.all_eq_true.mp all x m)).symm
      all_goals try contradiction
      all_goals
        obtain ⟨front,q,back,order,yes,_⟩ := List.findSome?_eq_some_iff.mp hit
        split at yes
        · contradiction
        rename_i enough
        split at yes
        · contradiction
        obtain ⟨bs,got,rfl⟩ := Option.map_eq_some_iff.mp yes
        intro x m
        obtain ⟨sub,ok,look⟩ := collect_ok got
          (List.mem_eraseDups.mpr (List.mem_map_of_mem (f := reply q) m))
        have good := (ih ok).2 x (List.mem_filter.mpr ⟨m,by simp⟩)
        rw [runWith,ite_eq_left ⟨by simp [order],Nat.le_of_not_lt enough⟩,look]
        exact good

omit [DecidableEq H] in
private theorem child {cases : List S} {n money : Nat} {q : Q} {bs : List (R × Tree Q R H)}
    (sol : SolvesWith reply secret questions cost cases (n+1) money (.ask q bs))
    (r : R) (mem : r ∈ cases.map (reply q)) :
    (q ∈ questions ∧ cost q ≤ money) ∧ ∃ tree, SolvesWith reply secret questions cost (branch reply cases q r) n (money - cost q) tree := by
  obtain ⟨s,inside,rfl⟩ := List.mem_map.mp mem
  have one := sol.2 s inside
  rw [runWith] at one
  split at one
  · rename_i avail
    obtain ⟨tree,found,_⟩ := Option.bind_eq_some_iff.mp one
    refine ⟨avail,tree,List.ne_nil_of_mem (a := s) (List.mem_filter.mpr ⟨inside,by simp⟩),?_⟩
    intro x m
    have ⟨mx,e⟩ := List.mem_filter.mp m
    have good := sol.2 x mx
    rw [runWith,ite_eq_left avail,beq_iff_eq.mp e,found] at good
    exact good
  · contradiction

private theorem required {cases : List S} {d m : Nat} {tree : Tree Q R H}
    (ok : SolvesWith reply secret questions cost cases d m tree)
    (menu : List Q) (cover : ∀ q ∈ questions, cost q ≤ m → q ∈ menu)
    (all : List S) (sub : cases.Sublist all) :
    ∃ k, k ≤ d ∧ k * leastPrice menu cost ≤ m ∧
      outside secret cases ≤ k * strength reply menu all := by
  induction d generalizing m tree cases with
  | zero | succ d ih =>
    cases tree with
    | guess h =>
      have none : cases.countP (fun s => secret s != h) = 0 := by
        apply List.countP_eq_zero.mpr
        intro s mem
        have yes := ok.2 s mem
        simp only [runWith,Option.some.injEq] at yes
        simp [yes]
      refine ⟨0,Nat.zero_le _,by simp,?_⟩
      simpa [none] using outside_le secret cases h
    | ask q bs =>
      obtain ⟨r,mem,largest⟩ := outside_attained (reply q) ok.1
      obtain ⟨x,hx,_⟩ := List.mem_map.mp mem
      try exact (by simpa [runWith] using ok.2 x hx : False).elim
      all_goals
        obtain ⟨⟨hq,pay⟩,t,valid⟩ := child reply secret questions cost ok r mem
        have available := cover q hq pay
        have price : leastPrice menu cost ≤ cost q := by
          unfold leastPrice
          cases h : (menu.map cost).min? with
          | none => exact Nat.zero_le _
          | some n => exact (List.min?_eq_some_iff.mp h).2 _ (List.mem_map_of_mem available)
        have cut : outside (reply q) cases ≤ strength reply menu all := by
          apply Nat.le_trans (outside_mono (reply q) sub)
          have hit := List.mem_map_of_mem (f := fun a => outside (reply a) all) available
          unfold strength
          cases h : (menu.map fun a => outside (reply a) all).max? with
          | none => rw [List.max?_eq_none_iff.mp h] at hit; contradiction
          | some n => exact (List.max?_eq_some_iff.mp h).2 _ hit
        obtain ⟨k,depth,spent,elim⟩ := ih valid (fun a ma le => cover a ma (by omega))
          (List.filter_sublist.trans sub)
        obtain ⟨v,_,eq⟩ := outside_attained secret valid.1
        have localBound := split_count (reply q) cases r (fun s => secret s != v)
        change _ ≤ (branch reply cases q r).countP _ + _ at localBound
        rw [← eq,← largest] at localBound
        refine ⟨k+1,by omega,by rw [Nat.succ_mul]; omega,?_⟩
        rw [Nat.succ_mul]
        exact Nat.le_trans (outside_le secret cases v) (by omega)

private theorem menu_bounds {cases : List S} {d m : Nat} {tree : Tree Q R H}
    (ok : SolvesWith reply secret questions cost cases d m tree) (menu : List Q)
    (cover : ∀ q ∈ questions, cost q ≤ m → q ∈ menu) :
    depthBound reply secret menu cases ≤ d ∧
      depthBound reply secret menu cases * leastPrice menu cost ≤ m := by
  obtain ⟨k,depth,spent,elim⟩ := required reply secret questions cost ok menu cover cases (.refl _)
  have bound : depthBound reply secret menu cases ≤ k := by
    unfold depthBound
    dsimp only
    by_cases h : strength reply menu cases = 0
    · simp [h]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul]
    omega
  exact ⟨Nat.le_trans bound depth,Nat.le_trans (Nat.mul_le_mul_right _ bound) spent⟩

theorem SolvesWith.bounds {cases : List S} {d m : Nat} {tree : Tree Q R H}
    (ok : SolvesWith reply secret questions cost cases d m tree) :
    let bound := budgetBound reply secret questions cost cases m
    bound.1 ≤ d ∧ bound.2 ≤ m :=
  menu_bounds reply secret questions cost ok (questions.filter fun q => cost q ≤ m)
    (fun _ mem le => List.mem_filter.mpr ⟨mem,decide_eq_true le⟩)

private theorem search_complete {cases : List S} {n money : Nat} {tree : Tree Q R H}
    (sol : SolvesWith reply secret questions cost cases n money tree) {budget cash : Nat}
    (le : n ≤ budget ∨ cases.length ≤ budget + 1)
    (funds : money ≤ cash ∨ budget * maxCost questions cost ≤ cash) :
    (search reply secret questions cost budget cash cases).isSome := by
  induction n generalizing cases tree money budget cash with
  | zero | succ n ih =>
    cases cases with
    | nil => exact (sol.1 rfl).elim
    | cons s rest =>
      by_cases all : (s::rest).all (fun x => secret x == secret s)
      · cases budget <;> rw [search,ite_eq_left all] <;> rfl
      cases tree with
      | guess h =>
        exfalso
        apply all
        apply List.all_eq_true.mpr
        intro x m
        have left := sol.2 x m
        have right := sol.2 s (by simp)
        simp only [runWith,Option.some.injEq] at left right
        exact beq_iff_eq.mpr (left.symm.trans right)
      | ask q bs =>
        try exact (by simpa [runWith] using sol.2 s (by simp) : False).elim
        all_goals
          have ⟨avail,sub,ok⟩ := child reply secret questions cost sol (reply q s)
            (List.mem_map_of_mem (by simp))
          by_cases same : (s::rest).all (fun x => reply q x == reply q s)
          · have eq : branch reply (s::rest) q (reply q s) = s::rest :=
              List.filter_eq_self.mpr (List.all_eq_true.mp same)
            rw [eq] at ok
            exact ih ok (by omega) (by omega)
          have shrink (r : R) :
              (branch reply (s::rest) q r).length < (s::rest).length := by
            apply Nat.lt_of_not_ge
            intro ge
            have eq := List.Sublist.eq_of_length_le (List.filter_sublist (l := s::rest)
              (p := fun x => reply q x == r)) ge
            have allR := List.filter_eq_self.mp eq
            have h := beq_iff_eq.mp (allR s (by simp))
            apply same
            rw [h]
            exact List.all_eq_true.mpr allR
          cases budget with
          | zero =>
            have positive : 0 < (branch reply (s::rest) q (reply q s)).length := List.length_pos_iff.mpr
                (List.ne_nil_of_mem (a := s) (List.mem_filter.mpr ⟨by simp,by simp⟩))
            have := shrink (reply q s)
            omega
          | succ k =>
            rw [search,ite_eq_right all]
            apply Option.isSome_iff_ne_none.mpr
            intro fail
            have bound := cost_le questions cost avail.1
            rw [Nat.succ_mul] at funds
            have no := List.findSome?_eq_none_iff.mp fail q avail.1
            rw [ite_eq_right (show ¬ cash < cost q by omega),ite_eq_right same,Option.map_eq_none_iff] at no
            suffices yes : (collect
                (fun r => search reply secret questions cost k (cash - cost q) (branch reply (s::rest) q r))
                ((s::rest).map (reply q)).eraseDups).isSome by
              rw [no] at yes
              contradiction
            apply collect_all
            intro r m
            obtain ⟨_,t,works⟩ := child reply secret questions cost sol r (List.mem_eraseDups.mp m)
            exact ih works (by have := shrink r; omega) (by omega)

omit [DecidableEq H] in
theorem runWith_eq {x y : S} (depth money : Nat) (tree : Tree Q R H)
    (same : ∀ q ∈ questions, cost q ≤ money → reply q x = reply q y) :
    runWith reply questions cost x depth money tree = runWith reply questions cost y depth money tree := by
  induction depth generalizing money tree with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | guess => rfl
    | ask q bs =>
      rw [runWith,runWith]
      split
      · rename_i ok
        rw [same q ok.1 ok.2]
        cases bs.lookup (reply q y) with
        | none => rfl
        | some t => exact ih _ t (fun a m le => same a m (by omega))
      · rfl

theorem SolvesWith.clear {cases : List S} {depth money : Nat} {tree : Tree Q R H}
    (ok : SolvesWith reply secret questions cost cases depth money tree) :
    ambiguity? reply secret (questions.filter fun q => cost q ≤ money) cases = none := by
  cases hit : ambiguity? reply secret (questions.filter fun q => cost q ≤ money) cases with
  | none => rfl
  | some pair =>
    obtain ⟨x,y⟩ := pair
    obtain ⟨hx,hy,diff,same⟩ := ambiguity_some reply secret hit
    have eq := runWith_eq reply questions cost (x := x) (y := y) depth money tree
      (fun q m le => same q (List.mem_filter.mpr ⟨m,decide_eq_true le⟩))
    rw [ok.2 x hx,ok.2 y hy] at eq
    exact (diff (Option.some.inj eq)).elim

theorem solveWith_sound {n money : Nat} {cases : List S} {tree : Tree Q R H}
    (hit : solveWith reply secret questions cost n money cases = some tree) :
    SolvesWith reply secret questions cost cases n money tree := by
  unfold solveWith at hit
  split at hit
  · contradiction
  · dsimp only at hit
    split at hit
    · contradiction
    · exact search_sound reply secret questions cost hit

private theorem complete {cases : List S} {n money : Nat} {tree : Tree Q R H}
    (sol : SolvesWith reply secret questions cost cases n money tree) {budget cash : Nat}
    (le : n ≤ budget ∨ cases.length ≤ budget + 1)
    (funds : money ≤ cash ∨ budget * maxCost questions cost ≤ cash) :
    (solveWith reply secret questions cost budget cash cases).isSome := by
  have result := search_complete reply secret questions cost sol le funds
  obtain ⟨plan,hit⟩ := Option.isSome_iff_exists.mp result
  have ok := search_sound reply secret questions cost hit
  have ⟨depth,spent⟩ := SolvesWith.bounds reply secret questions cost ok
  simp [solveWith,SolvesWith.clear reply secret questions cost ok,hit,
    Nat.not_lt_of_le depth,Nat.not_lt_of_le spent]

theorem solveWith_iff (depth money : Nat) (cases : List S) :
    (solveWith reply secret questions cost depth money cases).isSome ↔
      ∃ tree, SolvesWith reply secret questions cost cases depth money tree := by
  constructor
  · intro yes
    obtain ⟨tree,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨tree,solveWith_sound reply secret questions cost hit⟩
  · rintro ⟨_,ok⟩
    exact complete reply secret questions cost ok (.inl (Nat.le_refl _)) (.inl (Nat.le_refl _))

/-- Minimum worst-case cost across all finite decision trees. The search uses
at most one fewer question than the number of scenarios on every path. -/
def minimumCost? (cases : List S) :=
  let depth := cases.length - 1
  Threshold.findWith? (fun money => solveWith reply secret questions cost depth money cases)
    (depth * maxCost questions cost)

theorem minimumCost_spec (cases : List S) :
    match minimumCost? reply secret questions cost cases with
    | none => ∀ depth money tree, ¬ SolvesWith reply secret questions cost cases depth money tree
    | some (money,tree) =>
      SolvesWith reply secret questions cost cases (cases.length-1) money tree ∧
      ∀ d k other, SolvesWith reply secret questions cost cases d k other → money ≤ k := by
  let depth := cases.length-1
  let cap := depth * maxCost questions cost
  let search := fun k => solveWith reply secret questions cost depth k cases
  let feasible := fun k => ∃ d tree, SolvesWith reply secret questions cost cases d k tree
  have check (k) : (search k).isSome ↔ feasible k := by
    constructor
    · intro found
      exact ⟨depth,(solveWith_iff reply secret questions cost depth k cases).mp found⟩
    · rintro ⟨_,_,ok⟩
      exact complete reply secret questions cost ok (.inr (by unfold depth; omega))
        (.inl (Nat.le_refl _))
  have spec := Threshold.findWith_spec feasible search check (fun ⟨_,_,ok⟩ le =>
    (check _).mp (complete reply secret questions cost ok (.inr (by unfold depth; omega))
      (.inl le))) cap
  unfold minimumCost?
  change match Threshold.findWith? search cap with
    | none => _
    | some (_,_) => _
  cases h : Threshold.findWith? search cap with
  | none =>
    rw [h] at spec
    intro d k tree ok
    exact spec cap (Nat.le_refl _) ((check cap).mp (complete reply secret questions cost ok
      (.inr (by unfold depth; omega)) (.inr (Nat.le_refl _))))
  | some pair =>
    obtain ⟨k,tree⟩ := pair
    rw [h] at spec
    obtain ⟨hit,_,_,least⟩ := spec
    exact ⟨solveWith_sound reply secret questions cost hit,fun d m other ok => least m ⟨d,other,ok⟩⟩

omit [DecidableEq H] in
theorem runWith_free (s : S) (n : Nat) (tree : Tree Q R H) :
    runWith reply questions (fun _ => 0) s n 0 tree = run reply questions s n tree := by
  induction n generalizing tree with
  | zero => cases tree <;> rfl
  | succ n ih =>
    cases tree with
    | guess => rfl
    | ask q bs =>
      simp only [runWith,run,Nat.le_refl,and_true,Nat.sub_zero]
      rw [funext ih]

omit [DecidableEq H] in
private theorem free_iff (cases : List S) (n : Nat) (tree : Tree Q R H) :
    SolvesWith reply secret questions (fun _ => 0) cases n 0 tree ↔
      Solves reply secret questions cases n tree := by
  simp only [SolvesWith,Solves,runWith_free]

theorem Solves.depthBound_le {cases : List S} {depth : Nat} {tree : Tree Q R H}
    (ok : Solves reply secret questions cases depth tree) :
    depthBound reply secret questions cases ≤ depth := by
  have free := (free_iff reply secret questions cases depth tree).mpr ok
  exact (menu_bounds reply secret questions (fun _ => 0) free questions
    (fun _ mem _ => mem)).1

/-- Search with a question limit and no additional cost constraint. -/
def solve (budget : Nat) (cases : List S) :=
  solveWith reply secret questions (fun _ => 0) budget 0 cases

theorem solve_sound {n : Nat} {cases : List S} {tree : Tree Q R H}
    (hit : solve reply secret questions n cases = some tree) :
    Solves reply secret questions cases n tree :=
  (free_iff reply secret questions cases n tree).mp
    (solveWith_sound reply secret questions (fun _ => 0) hit)

theorem solve_complete {cases : List S} {n : Nat} {tree : Tree Q R H}
    (sol : Solves reply secret questions cases n tree) {budget : Nat}
    (le : n ≤ budget ∨ cases.length ≤ budget + 1) :
    (solve reply secret questions budget cases).isSome :=
  complete reply secret questions (fun _ => 0) ((free_iff reply secret questions cases n tree).mpr sol)
    le (.inl (Nat.le_refl _))

theorem solve_iff (budget : Nat) (cases : List S) :
    (solve reply secret questions budget cases).isSome ↔
      ∃ tree, Solves reply secret questions cases budget tree := by
  constructor
  · intro yes
    obtain ⟨tree,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨tree,solve_sound reply secret questions hit⟩
  · rintro ⟨_,ok⟩
    exact solve_complete reply secret questions ok (.inl (Nat.le_refl _))

/-- Minimum worst-case question count and a tree attaining it. Each useful
question removes at least one scenario on every branch. -/
def minimum? (cases : List S) :=
  Threshold.findWith? (fun n => solve reply secret questions n cases) (cases.length-1)

theorem minimum_spec (cases : List S) :
    match minimum? reply secret questions cases with
    | none => ∀ n tree, ¬ Solves reply secret questions cases n tree
    | some (n,tree) => Solves reply secret questions cases n tree ∧
        n ≤ cases.length-1 ∧ ∀ k other, Solves reply secret questions cases k other → n ≤ k := by
  have spec := Threshold.findWith_spec
    (fun n => ∃ tree, Solves reply secret questions cases n tree)
    (fun n => solve reply secret questions n cases)
    (fun n => solve_iff reply secret questions n cases)
    (fun ⟨_,ok⟩ le => (solve_iff reply secret questions _ _).mp
      (solve_complete reply secret questions ok (.inl le))) (cases.length-1)
  unfold minimum?
  cases h : Threshold.findWith? (fun n => solve reply secret questions n cases) (cases.length-1) with
  | none =>
    rw [h] at spec
    intro n tree ok
    exact spec _ (Nat.le_refl _) ((solve_iff reply secret questions _ cases).mp
      (solve_complete reply secret questions ok (.inr (by omega))))
  | some pair =>
    obtain ⟨n,tree⟩ := pair
    rw [h] at spec
    obtain ⟨hit,_,bound,least⟩ := spec
    exact ⟨solve_sound reply secret questions hit,bound,fun k other ok => least k ⟨other,ok⟩⟩

private theorem tabulate {B : Type} (valid : R → B → Prop) (rs : List R)
    (each : ∀ r ∈ rs, ∃ b, valid r b) :
    ∃ bs : List (R × B), ∀ r ∈ rs, ∃ b, bs.lookup r = some b ∧ valid r b := by
  induction rs with
  | nil => exact ⟨[],by simp⟩
  | cons r rs ih =>
    obtain ⟨b,works⟩ := each r (by simp)
    obtain ⟨bs,ok⟩ := ih (fun a m => each a (.tail _ m))
    refine ⟨(r,b)::bs,?_⟩
    intro a mem
    by_cases same : a = r
    · subst a
      exact ⟨b,List.lookup_cons_self,works⟩
    obtain ⟨v,found,good⟩ := ok a ((List.mem_cons.mp mem).resolve_left same)
    rw [List.lookup_cons,show (a == r) = false by simp [same]]
    exact ⟨v,found,good⟩

private theorem clear_plan {menu : List Q} {cases : List S} (ne : cases ≠ [])
    (available : menu ⊆ questions) (clear : ambiguity? reply secret menu cases = none) :
    ∃ tree, Solves reply secret questions cases menu.length tree := by
  induction menu generalizing cases with
  | nil =>
    cases cases with
    | nil => contradiction
    | cons s rest =>
      rw [ambiguity?,Option.map_eq_none_iff] at clear
      refine ⟨.guess (secret s),ne,?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | m
      · rfl
      · have eq := List.find?_eq_none.mp clear x m
        have same : secret x = secret s := by simpa using eq
        simp [run,same]
  | cons q qs ih =>
    cases cases with
    | nil => contradiction
    | cons s rest =>
      rw [ambiguity?] at clear
      split at clear
      · rename_i all
        refine ⟨.guess (secret s),ne,?_⟩
        intro x m
        simpa [run] using (beq_iff_eq.mp (List.all_eq_true.mp all x m)).symm
      let answers := ((s::rest).map (reply q)).eraseDups
      have each (r) (m : r ∈ answers) :
          ∃ tree, Solves reply secret questions (branch reply (s::rest) q r) qs.length tree := by
        obtain ⟨x,hx,h⟩ := List.mem_map.mp (List.mem_eraseDups.mp m)
        exact ih (List.ne_nil_of_mem (a := x) (List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr h⟩))
          (fun _ hq => available (.tail _ hq)) (List.findSome?_eq_none_iff.mp clear r m)
      obtain ⟨bs,ok⟩ := tabulate
        (fun r => Solves reply secret questions (branch reply (s::rest) q r) qs.length) answers each
      refine ⟨.ask q bs,ne,?_⟩
      intro x m
      obtain ⟨tree,look,works⟩ := ok (reply q x)
        (List.mem_eraseDups.mpr (List.mem_map_of_mem m))
      rw [List.length_cons,run,ite_eq_left (available (List.mem_cons_self ..)),look]
      exact works.2 x (List.mem_filter.mpr ⟨m,by simp⟩)

/-- With no spending or depth cap, identical replies for different secrets
are the only obstruction on a nonempty set of scenarios. -/
theorem ambiguity_none_iff {cases : List S} (ne : cases ≠ []) :
    ambiguity? reply secret questions cases = none ↔
      ∃ n tree, Solves reply secret questions cases n tree := by
  constructor
  · exact fun clear => ⟨questions.length,clear_plan reply secret questions ne (List.Subset.refl _) clear⟩
  · rintro ⟨n,tree,ok⟩
    have free := (free_iff reply secret questions cases n tree).mpr ok
    have clear := SolvesWith.clear reply secret questions (fun _ => 0) free
    rw [List.filter_eq_self.mpr (by simp)] at clear
    exact clear

end Gamelib.Inquiry
