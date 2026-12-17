import Gamelib.Time.TimedModifier.Value

open Gamelib Gamelib.TimedEffect

private def bonus (m : Modifier) : Booking Unit (TimedEffect Unit (List Modifier)) :=
  ⟨(),⟨(),⟨2,6,by decide⟩,[m]⟩,⟨2,4,by decide⟩⟩

private def plan := [bonus (.add 1),bonus (.add 1),bonus (.multiply (-2))]
private def bases : Interval Rat := ⟨1,3,by decide⟩

-- The booking ends before the original request. The two additions both count.
#guard value plan 3 1 == 3
#guard value plan 3 2 == -10
#guard value plan 3 4 == 3
#guard valueInRange plan bases ⟨-10,-6,by decide⟩ 2
#guard !valueInRange plan bases ⟨-9,-6,by decide⟩ 2
#guard !valueInRange plan bases ⟨-10,-7,by decide⟩ 3
#guard valueInRange plan ⟨2,2,by decide⟩ ⟨-8,-8,by decide⟩ 3
#guard !valueInRange plan ⟨2,2,by decide⟩ ⟨-8,-8,by decide⟩ 4

example (allowed : Interval Rat) (t : Nat) :
    valueInRange plan bases allowed t ↔
      ∀ x, bases.contains x → allowed.contains (value plan x t) :=
  valueInRange_iff plan bases allowed t
