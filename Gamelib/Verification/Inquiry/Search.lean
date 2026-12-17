import Gamelib.Verification.Inquiry.Replay
import Gamelib.Verification.Inquiry.Ambiguity
import Gamelib.Verification.Inquiry.Bounds
import Gamelib.Core.Threshold.Witness

namespace Gamelib.Inquiry

variable {S Q R H : Type} [DecidableEq R]
variable (reply : Q → S → R) (secret : S → H) (questions : List Q)
variable (cost : Q → Nat)
variable [DecidableEq H]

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
          have ⟨avail,sub,_,ok⟩ := SolvesWith.child reply secret questions cost sol (reply q s)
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
            obtain ⟨_,t,_,works⟩ := SolvesWith.child reply secret questions cost sol r (List.mem_eraseDups.mp m)
            exact ih works (by have := shrink r; omega) (by omega)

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

/-- Search with a question limit and no additional cost constraint. -/
def solve (budget : Nat) (cases : List S) :=
  solveWith reply secret questions (fun _ => 0) budget 0 cases

theorem solve_sound {n : Nat} {cases : List S} {tree : Tree Q R H}
    (hit : solve reply secret questions n cases = some tree) :
    Solves reply secret questions cases n tree :=
  (solvesWith_free_iff reply secret questions cases n tree).mp
    (solveWith_sound reply secret questions (fun _ => 0) hit)

theorem solve_complete {cases : List S} {n : Nat} {tree : Tree Q R H}
    (sol : Solves reply secret questions cases n tree) {budget : Nat}
    (le : n ≤ budget ∨ cases.length ≤ budget + 1) :
    (solve reply secret questions budget cases).isSome :=
  complete reply secret questions (fun _ => 0) ((solvesWith_free_iff reply secret questions cases n tree).mpr sol)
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

end Gamelib.Inquiry
