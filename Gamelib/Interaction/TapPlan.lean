import Gamelib.Interaction.TapPlan.Basic
import Gamelib.Interaction.TapPlan.Instant
import Gamelib.Interaction.TapPlan.Spaced
import Gamelib.Interaction.TapPlan.Spaced.Diagnosis
import Gamelib.Interaction.TapPlan.Held
import Gamelib.Interaction.TapPlan.Repair

namespace Gamelib.InputCue

variable {K : Type} [DecidableEq K] (gap : K → Nat) (cs : List (InputCue K))

/-- Zero hold and recovery preserve the exact conflict indices. -/
theorem heldConflict_gap :
    heldConflict? (fun k => { gap := gap k }) cs = spacedConflict? gap cs := by
  rw [heldConflict?,planHeld_gap,spacedConflict?]

/-- Zero hold and recovery preserve all single-row repair indices. -/
theorem heldRepairs_gap :
    heldRepairs? (fun k => { gap := gap k }) cs = spacedRepairs? gap cs := by
  rw [heldRepairs?,planHeld_gap,spacedRepairs?]

end Gamelib.InputCue
