import Gamelib.Core.Threshold.Pairs
import Gamelib.Simulation.AttemptMenu.Cache

namespace Gamelib.AttemptMenu
variable {S A : Type} (menu : AttemptMenu S A)
variable [DecidableEq S] [Hashable S]

-- If success requires a draw, every feasible budget must pay for an opening.
-- Use cap + 1 when the menu has no affordable action.
private def openingFloor (start : S) (cap : Nat) (target : Rat) :=
  if menu.goal start ∨ target ≤ 0 then 0
  else (menu.actions start).foldr (fun a b => min (menu.draw start a).cost b) (cap+1)

omit [Hashable S] in
private theorem openingFloor_le (start : S) (cap n b : Nat) (target : Rat)
    (hit : target ≤ (menu.best start b n).value) : menu.openingFloor start cap target ≤ b := by
  unfold openingFloor
  split
  · exact Nat.zero_le _
  rename_i active
  have miss : ¬menu.goal start := fun h => active (Or.inl h)
  cases choice : (menu.best start b n).choice with
  | none =>
    rw [← policy_successChance] at hit
    have zero : menu.policy.successChance start b n = 0 := by
      cases n with
      | zero => simp [AttemptPolicy.successChance_zero,policy,miss]
      | succ n => simp [AttemptPolicy.successChance_step,policy,miss,choice]
    exact False.elim (active (Or.inr (zero ▸ hit)))
  | some a =>
    obtain ⟨mem,price⟩ := menu.best_choice choice
    apply Nat.le_trans _ price
    generalize menu.actions start = xs at mem ⊢
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp mem with rfl|m
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih m)

/-- Minimal (attempt limit, budget) pairs that reach the target. Both caps are
inclusive. Results appear in increasing order of attempts. -/
def resourceFrontier (start : S) (maxAttempts maxBudget : Nat) (target : Rat) :=
  Threshold.minimalPairsFrom (fun n b => menu.reachesCached start b n target)
    (menu.openingFloor start maxBudget target) maxAttempts maxBudget

theorem resourceFrontier_spec (start : S) (maxAttempts maxBudget : Nat) (target : Rat) :
    (menu.resourceFrontier start maxAttempts maxBudget target).Pairwise
      (fun p q => p.1 < q.1) ∧
    ∀ n b, (n,b) ∈ menu.resourceFrontier start maxAttempts maxBudget target ↔
      n ≤ maxAttempts ∧ b ≤ maxBudget ∧ target ≤ menu.policy.successChance start b n ∧
      ∀ k c, k ≤ n → c ≤ b → ∀ p, menu.Allows p → target ≤ p.successChance start c k →
        k = n ∧ c = b := by
  simp only [resourceFrontier,reachesCached_eq,reaches_eq,policy_successChance]
  obtain ⟨sorted,mem⟩ := Threshold.minimalPairsFrom_spec
    (fun n b => decide (target ≤ (menu.best start b n).value)) (by
      intro n b k c time funds ok
      exact decide_eq_true (Rat.le_trans (of_decide_eq_true ok)
        (menu.best_mono_resources start funds time)))
    (menu.openingFloor start maxBudget target) maxAttempts maxBudget
  refine ⟨sorted,?_⟩
  intro n b
  rw [mem]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hn,_,hb,hit,minimal⟩
    refine ⟨hn,hb,hit,?_⟩
    intro k c time funds p legal ok
    have pass := Rat.le_trans ok (menu.best_optimal legal start c k)
    exact minimal k c time (menu.openingFloor_le start maxBudget k c target pass) funds pass
  · rintro ⟨hn,hb,hit,minimal⟩
    refine ⟨hn,menu.openingFloor_le start maxBudget n b target hit,hb,hit,fun k c time _ funds ok =>
      minimal k c time funds menu.policy menu.allows_policy ?_⟩
    rwa [policy_successChance]

/-- Every feasible allocation within the caps has a listed alternative that
requires no more attempts and no more money. -/
theorem resourceFrontier_covers {start : S} {maxAttempts maxBudget : Nat} {target : Rat}
    (n b : Nat) (hn : n ≤ maxAttempts) (hb : b ≤ maxBudget)
    (p : AttemptPolicy S) (legal : menu.Allows p) (hit : target ≤ p.successChance start b n) :
    ∃ row ∈ menu.resourceFrontier start maxAttempts maxBudget target,
      row.1 ≤ n ∧ row.2 ≤ b := by
  by_cases smaller : ∃ k c, k ≤ n ∧ c ≤ b ∧ k+c < n+b ∧
      target ≤ menu.policy.successChance start c k
  · obtain ⟨k,c,kn,cb,lt,ok⟩ := smaller
    obtain ⟨row,mem,hk,hc⟩ := resourceFrontier_covers k c
      (Nat.le_trans kn hn) (Nat.le_trans cb hb) menu.policy menu.allows_policy ok
    exact ⟨row,mem,Nat.le_trans hk kn,Nat.le_trans hc cb⟩
  refine ⟨(n,b),((menu.resourceFrontier_spec start maxAttempts maxBudget target).2 n b).mpr
    ⟨hn,hb,?_,?_⟩,Nat.le_refl _,Nat.le_refl _⟩
  · rw [policy_successChance]
    exact Rat.le_trans hit (menu.best_optimal legal start b n)
  intro k c kn cb q allowed ok
  have no : ¬k+c < n+b := by
    intro lt
    refine smaller ⟨k,c,kn,cb,lt,?_⟩
    rw [policy_successChance]
    exact Rat.le_trans ok (menu.best_optimal allowed start c k)
  omega
termination_by n+b
decreasing_by omega

end Gamelib.AttemptMenu
