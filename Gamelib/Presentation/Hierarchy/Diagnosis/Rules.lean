import Gamelib.Presentation.Hierarchy.Basic
import Gamelib.Verification.Assignment.Optimization.Costs
import Gamelib.Verification.Repair.Preferences

namespace Gamelib.AssetPlan

/-- Constraints that the designer wants to keep or remove together. -/
structure TreeRules (I S D R : Type) where
  groups : List (MountGroup (List S) S R) := []
  counts : List (Assignment.CountRule (List S × Asset I D)) := []
  limits : List (Assignment.Limit (List S × Asset I D)) := []

variable {I S D R L : Type} [DecidableEq S] [DecidableEq I]
  (plan : AssetPlan I (List S) D) (test : R → Asset I D → Bool)
  (paths : List (List S)) (rules : L → TreeRules I S D R) (labels : List L)
  (accept : Hierarchy I S D → Bool)

/-- A witness uses the caller's original catalog, paths and final check. -/
def MeetsTreeRules (parts : Hierarchy I S D) : Prop :=
  ∃ bs, plan.Fits paths bs ∧ parts = Hierarchy.ofBindings paths bs ∧ accept parts ∧
    ∀ l ∈ labels, Hierarchy.acceptsGroups test (rules l).groups parts ∧
      (∀ r ∈ (rules l).counts, r.accepts bs) ∧
      (∀ b ∈ (rules l).limits, b.measure.score bs ≤ b.maximum)

/-- Check a label on an assembled tree. Counts and limits use instance order. -/
def TreeRules.accepts (rule : TreeRules I S D R) (parts : Hierarchy I S D) :=
  let bs := parts.bindings
  Hierarchy.acceptsGroups test rule.groups parts &&
    (rule.counts.all fun r => r.accepts bs) &&
    (rule.limits.all fun b => b.accepts bs)

theorem TreeRules.accepts_iff (rule : TreeRules I S D R) (parts : Hierarchy I S D) :
    rule.accepts test parts ↔ Hierarchy.acceptsGroups test rule.groups parts ∧
      (∀ r ∈ rule.counts, r.accepts parts.bindings) ∧
      (∀ b ∈ rule.limits, b.measure.score parts.bindings ≤ b.maximum) := by
  simp only [TreeRules.accepts,Assignment.Limit.accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc]

/-- List rejected labels in input order, including repetitions.
This checks the supplied parts without searching for a replacement. -/
def TreeRules.missed (parts : Hierarchy I S D) :=
  Preference.missed (fun l => (rules l).accepts test) labels parts

theorem TreeRules.mem_missed (parts : Hierarchy I S D) (label : L) :
    label ∈ TreeRules.missed test rules labels parts ↔
      label ∈ labels ∧ (rules label).accepts test parts = false := by
  simp [missed,Preference.missed]

theorem TreeRules.missed_eq_nil_iff (parts : Hierarchy I S D) :
    TreeRules.missed test rules labels parts = [] ↔
      ∀ l ∈ labels, (rules l).accepts test parts := by
  simp [missed,Preference.missed,List.filter_eq_nil_iff]

theorem satisfies_iff_meetsTreeRules (parts : Hierarchy I S D) :
    Preference.Satisfies (fun l => (rules l).accepts test)
      (plan.MeetsTreeRules test paths rules [] accept) labels parts ↔
      plan.MeetsTreeRules test paths rules labels accept parts := by
  constructor
  · rintro ⟨⟨bs,fit,rfl,pass,_⟩,all⟩
    refine ⟨bs,fit,rfl,pass,fun l m => ?_⟩
    simpa only [TreeRules.accepts_iff,Hierarchy.bindings_ofBindings] using all l m
  · rintro ⟨bs,fit,rfl,pass,all⟩
    refine ⟨⟨bs,fit,rfl,pass,by simp⟩,fun l m => ?_⟩
    simpa only [TreeRules.accepts_iff,Hierarchy.bindings_ofBindings] using all l m


/-- Passing all selected labels extends an already valid assembly. -/
theorem meetsTreeRules_iff_no_missed (parts : Hierarchy I S D) :
    plan.MeetsTreeRules test paths rules labels accept parts ↔
      plan.MeetsTreeRules test paths rules [] accept parts ∧
        TreeRules.missed test rules labels parts = [] := by
  rw [TreeRules.missed_eq_nil_iff]
  exact (plan.satisfies_iff_meetsTreeRules test paths rules labels accept parts).symm

end Gamelib.AssetPlan
