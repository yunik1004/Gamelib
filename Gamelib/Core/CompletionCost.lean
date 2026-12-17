import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Indexed
import Gamelib.Core.FirstHit.Budget
import Gamelib.Core.Threshold.Basic

namespace Gamelib
namespace Distribution

variable (d : Distribution (Option Nat))

/-- Probability of finishing within budget. An absent cost means no completion. -/
def chanceWithin (budget : Nat) := d.probability fun cost => cost.any (· ≤ budget)

theorem chanceWithin_mono {a b : Nat} (le : a ≤ b) : d.chanceWithin a ≤ d.chanceWithin b := by
  apply d.probability_mono
  rintro ⟨cost,_⟩ _
  cases cost <;> simp <;> omega

private def maxCost : Nat :=
  let xs := 0 :: d.entries.map fun e => e.1.getD 0
  xs.max (by simp)

private theorem chanceWithin_max (budget : Nat) : d.chanceWithin budget ≤ d.chanceWithin d.maxCost := by
  apply d.probability_mono
  rintro ⟨cost,w⟩ mem
  cases cost with
  | none => simp
  | some n =>
    have m : n ∈ 0 :: d.entries.map (fun e => e.1.getD 0) :=
      List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨(some n,w),mem,rfl⟩)
    have le : n ≤ d.maxCost := List.le_max_of_mem m
    simp [le]

/-- The least nonnegative budget meeting the probability target, if attainable. -/
def minimumCost (target : Rat) : Option Nat :=
  Threshold.find? (fun n => decide (target ≤ d.chanceWithin n)) d.maxCost

theorem minimumCost_spec (target : Rat) :
    match d.minimumCost target with
    | none => ∀ n, ¬target ≤ d.chanceWithin n
    | some n => target ≤ d.chanceWithin n ∧ ∀ k, target ≤ d.chanceWithin k → n ≤ k := by
  have spec := Threshold.find_spec (fun n => decide (target ≤ d.chanceWithin n))
    (fun n => target ≤ d.chanceWithin n) (by simp)
    (fun ok le => Rat.le_trans ok (d.chanceWithin_mono le)) d.maxCost
  unfold minimumCost
  split <;> rename_i h <;> rw [h] at spec
  · exact fun n ok => spec _ (Nat.le_refl _) (Rat.le_trans ok (d.chanceWithin_max n))
  · exact ⟨spec.1,spec.2.2⟩

/-- Combine independent costs. Failure in either stage prevents completion. -/
def plusCost (other : Distribution (Option Nat)) : Distribution (Option Nat) :=
  (d.productWith other fun a b => do return (← a) + (← b)).compact

private def plusCostIndexed (other : Distribution (Option Nat)) : Distribution (Option Nat) :=
  let costs := d.productWith other fun a b => do return (← a) + (← b)
  Internal.compactAuto costs

@[csimp] private theorem plusCost_eq : plusCost = plusCostIndexed := by
  funext first second
  simp [plusCost, plusCostIndexed, Internal.compactAuto_eq]

theorem chanceWithin_plusCost (other : Distribution (Option Nat)) (budget : Nat) :
    (d.plusCost other).chanceWithin budget = d.expectation fun cost =>
      match cost with
      | none => 0
      | some n => if n ≤ budget then other.chanceWithin (budget-n) else 0 := by
  unfold plusCost chanceWithin
  rw [probability_compact,probability_productWith]
  apply congrArg d.expectation
  funext cost
  have zero : other.probability (fun _ => false) = 0 := by
    simpa [probability] using other.expectation_zero
  cases cost with
  | none => exact zero
  | some n =>
    dsimp only
    split
    · apply congrArg other.probability
      funext b
      cases b <;> simp <;> omega
    · rw [← zero]
      apply congrArg other.probability
      funext b
      cases b <;> simp <;> omega

end Distribution

namespace FirstHit
variable {A : Type} (hit : A → Bool)

/-- The cost of obtaining the first hit, retaining failure even with unlimited funds. -/
def hitCost (steps : List (Attempt A)) : Distribution (Option Nat) :=
  (spending hit steps (costThrough steps steps.length)).map fun (out,cost) =>
    out.map fun _ => cost

theorem hitCost_chanceWithin (steps : List (Attempt A)) (budget : Nat) :
    (hitCost hit steps).chanceWithin budget = probabilityWithin hit steps budget := by
  have full := (affordable_iff steps (costThrough steps steps.length) steps.length).mpr
    ⟨Nat.le_refl _,Nat.le_refl _⟩
  unfold hitCost Distribution.chanceWithin
  rw [spending_eq,probabilityWithin_eq,probabilityBy_eq]
  dsimp only
  rw [List.take_of_length_le full]
  unfold Distribution.probability
  rw [Distribution.expectation_map,Distribution.expectation_map]
  unfold Distribution.expectation
  apply congrArg (fun x : List Rat => x.sum /
    (((draw hit (steps.map Attempt.table)).entries.map Prod.snd).sum : Rat))
  apply List.map_congr_left
  rintro ⟨out,w⟩ mem
  have key : out ∈ (draw hit (steps.map Attempt.table)).entries.map Prod.fst :=
    List.mem_map_of_mem mem
  rw [draw_keys] at key
  cases out with
  | none => simp [unresolved]
  | some n =>
    simp [List.mem_range'] at key
    have le : n ≤ steps.length := by omega
    simp [unresolved,affordable_iff,le]

/-- Each stage starts a fresh schedule. All stages must succeed. -/
def completionCosts : List (List (Attempt A)) → Distribution (Option Nat)
  | [] => .certain (some 0)
  | stage :: rest => (hitCost hit stage).plusCost (completionCosts rest)

-- Keep the same order of outcomes and the same compaction after each stage.
private def completionCostsTR (stages : List (List (Attempt A))) : Distribution (Option Nat) :=
  stages.reverse.foldl (fun rest stage => (hitCost hit stage).plusCost rest) (.certain (some 0))

@[csimp] private theorem completionCosts_eq : @completionCosts = @completionCostsTR := by
  funext A hit stages
  unfold completionCostsTR
  rw [List.foldl_reverse]
  induction stages with
  | nil => rfl
  | cons stage rest ih => rw [completionCosts,List.foldr_cons,ih]

theorem completionCosts_single (steps : List (Attempt A)) (budget : Nat) :
    (completionCosts hit [steps]).chanceWithin budget = probabilityWithin hit steps budget := by
  rw [completionCosts,completionCosts,Distribution.chanceWithin_plusCost,← hitCost_chanceWithin]
  unfold Distribution.chanceWithin Distribution.probability
  apply congrArg (hitCost hit steps).expectation
  funext cost
  cases cost <;> simp [Distribution.expectation_certain]

end FirstHit
end Gamelib
