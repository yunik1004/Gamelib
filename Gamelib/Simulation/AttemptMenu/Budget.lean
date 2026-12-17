import Gamelib.Core.Threshold.Basic
import Gamelib.Core.Threshold.Changes
import Gamelib.Simulation.AttemptMenu.Cache

namespace Gamelib.AttemptMenu
variable {S A : Type} (menu : AttemptMenu S A)
variable [DecidableEq S]

omit [DecidableEq S] in
/-- Search the inclusive budget range using optimal decisions at each balance. -/
def minimumBudget (start : S) (limit cap : Nat) (target : Rat) : Option Nat :=
  Threshold.find? (fun b => menu.reaches start b limit target) cap

theorem minimumBudget_spec (start : S) (limit cap : Nat) (target : Rat) :
    match menu.minimumBudget start limit cap target with
    | none => ∀ b, b ≤ cap → ∀ p, menu.Allows p → ¬target ≤ p.successChance start b limit
    | some b => b ≤ cap ∧ target ≤ menu.policy.successChance start b limit ∧
        ∀ k p, menu.Allows p → target ≤ p.successChance start k limit → b ≤ k := by
  have spec := Threshold.find_spec (fun b => decide (target ≤ (menu.best start b limit).value))
    (fun b => target ≤ (menu.best start b limit).value) (by simp)
    (fun ok le => Rat.le_trans ok (menu.best_mono start le limit)) cap
  simp only [minimumBudget,reaches_eq]
  split <;> rename_i h <;> rw [h] at spec
  · exact fun b le p legal ok => spec b le (Rat.le_trans ok (menu.best_optimal legal start b limit))
  · rw [menu.policy_successChance]
    exact ⟨spec.2.1,spec.1,fun k p legal ok =>
      spec.2.2 k (Rat.le_trans ok (menu.best_optimal legal start k limit))⟩

variable [Hashable S]

/-- Use a fresh cache at each budget tested by binary search. -/
def minimumBudgetCached (start : S) (limit cap : Nat) (target : Rat) :=
  Threshold.find? (fun b => menu.reachesCached start b limit target) cap

theorem minimumBudgetCached_eq (start : S) (limit cap : Nat) (target : Rat) :
    menu.minimumBudgetCached start limit cap target = menu.minimumBudget start limit cap target := by
  simp only [minimumBudgetCached,minimumBudget,reachesCached_eq]

/-- The best success probability at zero funds and at each budget where it
strictly increases. The cap is inclusive. -/
def budgetCurve (start : S) (limit cap : Nat) : List (Nat × Rat) :=
  Threshold.changePoints (fun b => (menu.solve start b limit).first.value) cap

theorem budgetCurve_spec (start : S) (limit cap : Nat) :
    (menu.budgetCurve start limit cap).Pairwise (fun x y => x.1 < y.1) ∧
    ∀ b chance, (b,chance) ∈ menu.budgetCurve start limit cap ↔
      b ≤ cap ∧ chance = (menu.best start b limit).value ∧
      (b = 0 ∨ (menu.best start (b-1) limit).value < chance) := by
  simp only [budgetCurve,fun b => (menu.solve_spec start b limit).1]
  have flat : ∀ a b k, a ≤ k → k ≤ b →
      (menu.best start a limit).value = (menu.best start b limit).value →
      (menu.best start k limit).value = (menu.best start a limit).value := by
    intro a b k lo hi eq
    exact Rat.le_antisymm (eq.symm ▸ menu.best_mono start hi limit)
      (menu.best_mono start lo limit)
  obtain ⟨sorted,mem⟩ := Threshold.changePoints_spec
    (fun b => (menu.best start b limit).value) flat cap
  refine ⟨sorted,?_⟩
  intro b chance
  rw [mem]
  have le := menu.best_mono start (Nat.sub_le b 1) limit
  constructor
  · rintro ⟨cap,rfl,zero|diff⟩
    · exact ⟨cap,rfl,Or.inl zero⟩
    · exact ⟨cap,rfl,Or.inr (Rat.lt_of_le_of_ne le diff)⟩
  · rintro ⟨cap,rfl,zero|lt⟩
    · exact ⟨cap,rfl,Or.inl zero⟩
    · exact ⟨cap,rfl,Or.inr fun eq => Rat.not_lt.mpr (eq ▸ Rat.le_refl) lt⟩

/-- Each row gives the least budget that attains its reported probability. -/
theorem budgetCurve_minimum {start : S} {limit cap b : Nat} {chance : Rat}
    (row : (b,chance) ∈ menu.budgetCurve start limit cap) :
    menu.minimumBudgetCached start limit cap chance = some b := by
  obtain ⟨ub,rfl,improved⟩ := ((menu.budgetCurve_spec start limit cap).2 b chance).mp row
  rw [minimumBudgetCached_eq]
  have spec := menu.minimumBudget_spec start limit cap (menu.best start b limit).value
  have hit : (menu.best start b limit).value ≤ menu.policy.successChance start b limit := by
    rw [policy_successChance]
    exact Rat.le_refl
  split at spec <;> rename_i h <;> rw [h]
  · exact False.elim (spec b ub menu.policy menu.allows_policy hit)
  · rename_i k
    have le := spec.2.2 b menu.policy menu.allows_policy hit
    apply congrArg some
    apply Nat.le_antisymm le
    apply Nat.le_of_not_lt
    intro lt
    have lower := spec.2.1
    rw [policy_successChance] at lower
    exact Rat.not_lt.mpr (Rat.le_trans lower
      (menu.best_mono start (show k ≤ b-1 by omega) limit)) (improved.resolve_left (by omega))

/-- Find the least attempt limit that reaches the target at this budget.
Probe short horizons before evaluating the inclusive cap. -/
def minimumAttempts (start : S) (budget cap : Nat) (target : Rat) :=
  Threshold.findGrowing? (fun n => menu.reachesCached start budget n target) cap

theorem minimumAttempts_spec (start : S) (budget cap : Nat) (target : Rat) :
    match menu.minimumAttempts start budget cap target with
    | none => ∀ n, n ≤ cap → ∀ p, menu.Allows p → ¬target ≤ p.successChance start budget n
    | some n => n ≤ cap ∧ target ≤ menu.policy.successChance start budget n ∧
        ∀ k p, menu.Allows p → target ≤ p.successChance start budget k → n ≤ k := by
  have spec := Threshold.findGrowing_spec
    (fun n => menu.reachesCached start budget n target)
    (fun n => target ≤ (menu.best start budget n).value)
    (fun n => by simp [reachesCached_eq,reaches_eq])
    (fun hit le => Rat.le_trans hit (menu.best_mono_resources start (Nat.le_refl _) le)) cap
  unfold minimumAttempts
  split at spec <;> rename_i h <;> rw [h]
  · exact fun k le p legal ok => spec k le (Rat.le_trans ok (menu.best_optimal legal start budget k))
  · simp only [policy_successChance]
    exact ⟨spec.2.1,spec.1,fun k p legal ok =>
      spec.2.2 k (Rat.le_trans ok (menu.best_optimal legal start budget k))⟩

end Gamelib.AttemptMenu
