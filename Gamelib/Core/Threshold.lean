namespace Gamelib.Threshold

variable (test : Nat → Bool) (P : Nat → Prop)

private def narrow (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if test mid then narrow lo mid else narrow (mid + 1) hi
  else hi
termination_by hi - lo
decreasing_by all_goals omega

private theorem narrow_spec (check : ∀ n, test n ↔ P n)
    (mono : ∀ {a b}, P a → a ≤ b → P b) (lo hi : Nat)
    (upper : P hi) (lower : ∀ n, P n → lo ≤ n) :
    P (narrow test lo hi) ∧ ∀ n, P n → narrow test lo hi ≤ n := by
  rw [narrow]
  split
  · dsimp only
    split
    · rename_i hit
      exact narrow_spec check mono _ _ ((check _).mp hit) lower
    · rename_i miss
      apply narrow_spec check mono _ _ upper
      intro n ok
      apply Nat.succ_le_of_lt
      exact Nat.lt_of_not_ge fun h => miss ((check _).mpr (mono ok h))
  · rename_i ge
    exact ⟨upper,fun n ok => Nat.le_trans (Nat.le_of_not_lt ge) (lower n ok)⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Find the first passing value for an upward-closed test with a known passing upper bound. -/
def least (upper : Nat) := narrow test 0 upper

theorem least_spec (check : ∀ n, test n ↔ P n) (mono : ∀ {a b}, P a → a ≤ b → P b)
    (upper : Nat) (ok : P upper) :
    P (least test upper) ∧ ∀ n, P n → least test upper ≤ n :=
  narrow_spec test P check mono 0 upper ok (fun _ _ => Nat.zero_le _)

/-- Check zero first, then search up to an inclusive limit. -/
def find? (limit : Nat) : Option Nat :=
  if test 0 then some 0
  else if test limit then some (narrow test 1 limit) else none

theorem find_spec (check : ∀ n, test n ↔ P n) (mono : ∀ {a b}, P a → a ≤ b → P b)
    (limit : Nat) :
    match find? test limit with
    | none => ∀ n, n ≤ limit → ¬ P n
    | some n => P n ∧ n ≤ limit ∧ ∀ k, P k → n ≤ k := by
  unfold find?
  by_cases zero : test 0
  · rw [ite_eq_left zero]
    exact ⟨(check 0).mp (by assumption),Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
  rw [ite_eq_right zero]
  by_cases yes : test limit
  · rw [ite_eq_left yes]
    have top := (check limit).mp yes
    have result := narrow_spec test P check mono 1 limit top (by
      intro n ok
      cases n with
      | zero => exact (zero ((check _).mpr ok)).elim
      | succ => omega)
    exact ⟨result.1,result.2 limit top,result.2⟩
  · rw [ite_eq_right yes]
    exact fun n le ok => yes ((check _).mpr (mono ok le))

/-- Greatest passing value up to an inclusive limit for a downward-closed test. -/
def greatest? (limit : Nat) : Option Nat :=
  (find? (fun n => test (limit - n)) limit).map (limit - ·)

theorem greatest_spec (check : ∀ n, test n ↔ P n)
    (down : ∀ {a b}, P b → a ≤ b → P a) (limit : Nat) :
    match greatest? test limit with
    | none => ∀ n, n ≤ limit → ¬ P n
    | some n => P n ∧ n ≤ limit ∧ ∀ k, k ≤ limit → P k → k ≤ n := by
  have spec := find_spec (fun n => test (limit - n)) (fun n => P (limit - n))
    (fun _ => check _) (fun h le => down h (by omega)) limit
  unfold greatest?
  cases eq : find? (fun n => test (limit - n)) limit <;> rw [eq] at spec
  · intro n le pass
    exact spec (limit - n) (by omega) (by rwa [show limit - (limit - n) = n by omega])
  · obtain ⟨ok,_,first⟩ := spec
    refine ⟨ok,Nat.sub_le ..,?_⟩
    intro k le pass
    have := first (limit - k) (by rwa [show limit - (limit - k) = k by omega])
    dsimp only
    omega

end Gamelib.Threshold
