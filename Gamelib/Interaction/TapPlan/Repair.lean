import Gamelib.Interaction.TapPlan.Held
import Gamelib.Verification.Assignment.Deletion

/-! Minimum-cost row deletions for tick charts with per-key timing rules. -/

namespace Gamelib.InputCue

variable {K : Type} [DecidableEq K] (timing : K → Timing) (gap : K → Nat)
  (editable : Nat → Bool) (cost : Nat → Nat) (budget : Nat) (cs : List (InputCue K))

theorem planHeld_sublist {rows subrows : List (InputCue K)} (sub : subrows.Sublist rows)
    (ok : (planHeld timing rows).isSome) : (planHeld timing subrows).isSome := by
  obtain ⟨_,fit⟩ := (planHeld_iff timing rows).mp ok
  obtain ⟨ys,_,valid⟩ := fit.sublist sub
  exact (planHeld_iff timing subrows).mpr ⟨ys,valid⟩

theorem planSpaced_sublist {rows subrows : List (InputCue K)} (sub : subrows.Sublist rows)
    (ok : (planSpaced gap rows).isSome) : (planSpaced gap subrows).isSome := by
  rw [← planHeld_gap] at ok ⊢
  exact planHeld_sublist _ sub ok

/-- Return a cheapest set of editable press and rest indices to delete.
The budget is inclusive. Equal costs favor retaining the earliest differing row. -/
def repairHeld : Option (List Nat) :=
  Assignment.repairByDeletion? (planHeld timing) editable cost budget cs (planHeld_sublist timing)

theorem repairHeld_spec :
    let allowed := (List.range cs.length).filter editable
    let works := fun ids => ∃ taps, HeldFits timing (Assignment.removeRows cs ids) taps
    match repairHeld timing editable cost budget cs with
    | none => ∀ ids, ids.Sublist allowed → works ids → budget < (ids.map cost).sum
    | some ids => ids.Sublist allowed ∧ works ids ∧ (ids.map cost).sum ≤ budget ∧
        ∀ other, other.Sublist allowed → works other → (ids.map cost).sum ≤ (other.map cost).sum := by
  have spec := Assignment.repairByDeletion_spec (planHeld timing) editable cost budget cs
    (planHeld_sublist timing) _ (planHeld_iff timing)
  unfold repairHeld
  cases h : Assignment.repairByDeletion? _ _ _ _ _ _ <;> rw [h] at spec <;> exact spec

/-- Repair a chart of instantaneous taps under per-key gaps. Return `none`
when no allowed deletion set fits the budget, or `some []` if already playable. -/
def repairSpaced : Option (List Nat) :=
  Assignment.repairByDeletion? (planSpaced gap) editable cost budget cs (planSpaced_sublist gap)

theorem repairSpaced_spec :
    let allowed := (List.range cs.length).filter editable
    let works := fun ids => ∃ taps, Fits (Assignment.removeRows cs ids) taps ∧ Spaced gap taps
    match repairSpaced gap editable cost budget cs with
    | none => ∀ ids, ids.Sublist allowed → works ids → budget < (ids.map cost).sum
    | some ids => ids.Sublist allowed ∧ works ids ∧ (ids.map cost).sum ≤ budget ∧
        ∀ other, other.Sublist allowed → works other → (ids.map cost).sum ≤ (other.map cost).sum := by
  have spec := Assignment.repairByDeletion_spec (planSpaced gap) editable cost budget cs
    (planSpaced_sublist gap) _ (planSpaced_iff gap)
  unfold repairSpaced
  cases h : Assignment.repairByDeletion? _ _ _ _ _ _ <;> rw [h] at spec <;> exact spec

/-- Zero hold and recovery preserve the exact deletion set, including ties. -/
theorem repairHeld_gap :
    repairHeld (fun k => { gap := gap k }) editable cost budget cs =
      repairSpaced gap editable cost budget cs := by
  unfold repairHeld repairSpaced
  rw [Assignment.repairByDeletion_eq,Assignment.repairByDeletion_eq,planHeld_gap]

end Gamelib.InputCue
