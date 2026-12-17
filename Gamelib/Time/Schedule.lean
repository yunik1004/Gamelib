import Gamelib.Time.Schedule.Booking
import Gamelib.Time.Schedule.Cycle
import Gamelib.Time.Schedule.Debounce.Bounded
import Gamelib.Time.Schedule.Debounce.Spacing
import Gamelib.Time.Schedule.Loop
import Gamelib.Time.Schedule.Quota
import Gamelib.Time.Spacetime.Basic

/-! Schedule tasks, repeat windows, limit event counts and debounce input. -/

namespace Gamelib

/-- Inputs carry the minimum over the entire interval, including intermediate dips. -/
def continuousHold (threshold prior minimum elapsed : Nat) :=
  if minimum < threshold then 0 else prior + elapsed

def prioritize {E : Type} (priority : E → Nat) (events : Timeline Nat E) :=
  events.mergeSort fun a b => if a.atTime == b.atTime then priority a.event ≤ priority b.event
    else a.atTime < b.atTime

end Gamelib
