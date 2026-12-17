import Gamelib.Time.Spacetime.Basic

/-! Filter repeated triggers by the time since the last accepted event for each key. -/

namespace Gamelib

/-- Sort by increasing time and keep the first event per key during a cooldown.
Equal timestamps retain input order. Suppressed events do not restart the clock.
An event exactly `gap` ticks after the previous accepted one qualifies. -/
def Timeline.debounce {E K : Type} [DecidableEq K] (key : E → K) (gap : Nat)
    (xs : Timeline Nat E) : Timeline Nat E :=
  let sorted := xs.mergeSort fun a b => a.atTime ≤ b.atTime
  let step := fun (acc : List (K × Nat) × Timeline Nat E) (e : Timed Nat E) =>
    let k := key e.event
    if acc.1.any (fun (other,t) => other == k && e.atTime < t + gap) then acc
    else ((k,e.atTime) :: acc.1.filter (·.1 != k),e :: acc.2)
  (sorted.foldl step ([],[])).2.reverse

end Gamelib
