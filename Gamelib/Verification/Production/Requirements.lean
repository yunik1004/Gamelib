import Gamelib.Simulation.Exchange.Basic

/-! Compute the opening inventory for a fixed recipe sequence and a final stock target. -/

namespace Gamelib.Exchange

variable {K : Type} [DecidableEq K]
variable (goal : List (K × Nat))

/-- Minimum opening stock for a fixed sequence that must leave the goal quantities intact. -/
def requiredFor (steps : List (Exchange K)) : Stock K :=
  required (steps ++ [⟨goal,[]⟩])

theorem requiredFor_iff (initial : Stock K) (steps : List (Exchange K)) :
    sufficient initial (requiredFor goal steps) ↔
      ∃ out, run initial steps = some out ∧ sufficient out (amount goal) := by
  unfold requiredFor
  rw [← run_iff,run_append]
  cases h : run initial steps with
  | none => simp
  | some out =>
    rw [Option.bind_some,run_iff]
    simp [sufficient,required,amount]

/-- Every recipe is available and the final inventory covers the whole goal. -/
def Produces (rules : List (Exchange K)) (initial : Stock K) (goal : List (K × Nat))
    (steps : List (Exchange K)) : Prop :=
  steps ⊆ rules ∧ ∃ out, run initial steps = some out ∧ sufficient out (amount goal)

/-- Check one supplied sequence against the recipe list and final inventory goal.
The final debit tests the goal without changing the caller's inventory. -/
def checkProduction (rules : List (Exchange K)) (initial : Stock K) (goal : List (K × Nat))
    (steps : List (Exchange K)) : Bool :=
  steps.all rules.contains &&
    let payments := steps ++ [⟨goal,[]⟩]
    decide (payments.length ≤ affordablePrefix initial payments)

theorem checkProduction_iff (rules : List (Exchange K)) (initial : Stock K)
    (goal : List (K × Nat)) (steps : List (Exchange K)) :
    checkProduction rules initial goal steps ↔ Produces rules initial goal steps := by
  unfold checkProduction Produces
  rw [← requiredFor_iff]
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq,
    affordablePrefix_iff,List.take_length,Nat.le_refl,true_and,requiredFor]
  exact and_congr_left fun _ => ⟨fun h _ mem => h _ mem,fun h _ mem => h mem⟩

end Gamelib.Exchange
