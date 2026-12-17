import Gamelib.Time.Schedule.Loop

namespace Gamelib

/-- The same tick unit applies to the file duration and both loop points. -/
def Audio.loopFits (duration first stop : Nat) : Bool :=
  first < stop && stop ≤ duration

/-- Validate loop points from clip metadata before mapping local ticks. -/
def Audio.loopWindow? (duration first stop : Nat) : Option Window :=
  if h : first < stop ∧ stop ≤ duration then some ⟨first,stop,h.1⟩ else none

theorem Audio.loopWindow_valid (duration first stop : Nat) :
    (loopWindow? duration first stop).isSome = loopFits duration first stop := by
  unfold loopWindow? loopFits
  split <;> simp_all

theorem Audio.loopWindow_bounds {duration first stop : Nat} {w : Window}
    (ok : loopWindow? duration first stop = some w) :
    w.start = first ∧ w.stop = stop ∧ ∀ t, w.loopTick t < duration := by
  unfold loopWindow? at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨rfl,rfl,fun t => Nat.lt_of_lt_of_le (Window.loopTick_lt _ t) h.2⟩
  contradiction

end Gamelib
