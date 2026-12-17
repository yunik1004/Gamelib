import Gamelib.Core.Memo
import Gamelib.Presentation.Hierarchy.Changes
import Gamelib.Verification.Assignment.Optimization.Costs

/-! Score edits to a hierarchy without running an assignment search. -/

namespace Gamelib.AssetPlan

variable {I S D : Type} [DecidableEq S] [DecidableEq I] (plan : AssetPlan I (List S) D)
  [DecidableEq D]

variable (old : Hierarchy I S D) (cost : List S → Nat)

-- Keep table construction outside the predicates that the solver calls for each candidate.
@[noinline] private def keepFrom (saved : Memoized (List S) (Option (Asset I D))) :
    Memoized (List S) (Asset I D → Bool) :=
  ⟨fun p a => saved.run p == some a⟩

/-- Prepare the retention predicate for repeated candidate checks. -/
def Hierarchy.prepareRetention (paths : List (List S)) :=
  keepFrom (memoList paths old.source)

theorem Hierarchy.prepareRetention_eq (paths : List (List S)) :
    (old.prepareRetention paths).run = old.retains := by
  simp only [Hierarchy.prepareRetention,keepFrom,memoList_eq]
  rfl

@[noinline] private def replacementCost (keep : List S → Asset I D → Bool) :
    Assignment.Objective (List S × Asset I D) :=
  .additive fun b => if keep b.1 b.2 then 0 else cost b.1

/-- Charge each new or replaced source entry at its path's price. -/
def Hierarchy.changeCost : Assignment.Objective (List S × Asset I D) :=
  replacementCost cost old.retains

/-- Prepare old source lookups for repeated scoring on one target layout.
Other paths still use the original hierarchy. -/
def Hierarchy.prepareChangeCost (paths : List (List S)) :
    Assignment.Objective (List S × Asset I D) :=
  replacementCost cost (old.prepareRetention paths).run

theorem Hierarchy.prepareChangeCost_eq (paths : List (List S)) :
    old.prepareChangeCost cost paths = old.changeCost cost := by
  rw [Hierarchy.prepareChangeCost,Hierarchy.prepareRetention_eq]
  rfl

/-- Score the bindings as supplied, including repeated paths. -/
theorem Hierarchy.changeCost_score (bs : List (List S × Asset I D)) :
    (old.changeCost cost).score bs = ((missed old.retains bs).map cost).sum := by
  unfold Hierarchy.changeCost replacementCost Assignment.Objective.additive missed
  dsimp only
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases h : old.retains b.1 b.2 <;> simp [h,ih]

theorem Hierarchy.changeCost_eq_of_resolved {paths : List (List S)} {bs : List (List S × Asset I D)}
    {next : Hierarchy I S D} (resolved : next.resolveSources paths = ([],bs)) :
    (old.changeCost cost).score bs = ((old.changes paths next).map cost).sum := by
  rw [Hierarchy.changeCost_score,old.missed_eq_changes resolved]

theorem changeCost_eq {paths : List (List S)} {bs : List (List S × Asset I D)}
    {next : Hierarchy I S D} (fit : plan.Fits paths bs)
    (all : ∀ b ∈ bs, next.source b.1 = some b.2) :
    (old.changeCost cost).score bs = ((old.changes paths next).map cost).sum := by
  exact old.changeCost_eq_of_resolved cost ((next.resolveSources_eq_iff paths bs).mpr ⟨fit.1,all⟩)

variable (remove : List S → Nat)

private def removalCost : Assignment.Objective (List S × Asset I D) :=
  .ofScore fun bs => ((old.removals (bs.map Prod.fst)).map remove).sum

/-- Pay for new or replaced entries and for every old path omitted from the layout. -/
def Hierarchy.editCost : Assignment.Objective (List S × Asset I D) :=
  (old.changeCost cost).add (removalCost old remove)

/-- Share source lookups across layouts. Each distinct target path is prepared
once. Removal charges still depend on the paths in the scored assignment. -/
def Hierarchy.prepareEditCost (layouts : List (List (List S))) :
    Assignment.Objective (List S × Asset I D) :=
  (old.prepareChangeCost cost layouts.flatten.eraseDups).add (removalCost old remove)

theorem Hierarchy.prepareEditCost_eq (layouts : List (List (List S))) :
    old.prepareEditCost cost remove layouts = old.editCost cost remove := by
  rw [Hierarchy.prepareEditCost,Hierarchy.prepareChangeCost_eq]
  rfl

/-- Charge each missed binding and each omitted instance in the old hierarchy. -/
theorem Hierarchy.editCost_score (bs : List (List S × Asset I D)) :
    (old.editCost cost remove).score bs =
      ((missed old.retains bs).map cost).sum +
      ((old.removals (bs.map Prod.fst)).map remove).sum := by
  unfold Hierarchy.editCost Assignment.Objective.add
  dsimp only
  rw [Hierarchy.changeCost_score]
  rfl

theorem Hierarchy.editCost_eq_of_resolved {paths : List (List S)} {bs : List (List S × Asset I D)}
    {next : Hierarchy I S D} (resolved : next.resolveSources paths = ([],bs)) :
    (old.editCost cost remove).score bs =
      ((old.changes paths next).map cost).sum + ((old.removals paths).map remove).sum := by
  rw [Hierarchy.editCost_score,old.missed_eq_changes resolved,
    ((next.resolveSources_eq_iff paths bs).mp resolved).1]

theorem editCost_eq {paths : List (List S)} {bs : List (List S × Asset I D)}
    {next : Hierarchy I S D} (fit : plan.Fits paths bs)
    (all : ∀ b ∈ bs, next.source b.1 = some b.2) :
    (old.editCost cost remove).score bs =
      ((old.changes paths next).map cost).sum + ((old.removals paths).map remove).sum := by
  exact old.editCost_eq_of_resolved cost remove
    ((next.resolveSources_eq_iff paths bs).mpr ⟨fit.1,all⟩)

end Gamelib.AssetPlan
