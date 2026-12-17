import Gamelib.Verification.Inquiry.Replay

namespace Gamelib.Inquiry

variable {S Q R H : Type} [DecidableEq R]
variable (reply : Q → S → R) (secret : S → H) (questions : List Q)
variable (cost : Q → Nat)
variable [DecidableEq H]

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

variable [DecidableEq Q]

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
        obtain ⟨⟨hq,pay⟩,t,_,valid⟩ := SolvesWith.child reply secret questions cost ok r mem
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

theorem Solves.depthBound_le {cases : List S} {depth : Nat} {tree : Tree Q R H}
    (ok : Solves reply secret questions cases depth tree) :
    depthBound reply secret questions cases ≤ depth := by
  have free := (solvesWith_free_iff reply secret questions cases depth tree).mpr ok
  exact (menu_bounds reply secret questions (fun _ => 0) free questions
    (fun _ mem _ => mem)).1

end Gamelib.Inquiry
