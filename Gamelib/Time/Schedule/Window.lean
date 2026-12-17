/-! Half-open time windows and their common active ticks. -/

namespace Gamelib

/-- Half-open windows allow adjacent appointments to share a boundary. -/
structure Window where
  start : Nat
  stop : Nat
  ordered : start < stop := by decide
  deriving Repr, DecidableEq

def Window.active (w : Window) (t : Nat) : Bool := w.start ≤ t && t < w.stop
def Window.overlap (w v : Window) : Bool := w.start < v.stop && v.start < w.stop

theorem Window.shared (a b : Window) :
    a.overlap b ↔ ∃ t, a.active t ∧ b.active t := by
  have := a.ordered
  have hb := b.ordered
  simp [active,overlap]
  constructor
  · intro h; exact ⟨max a.start b.start, by omega⟩
  · rintro ⟨t,h⟩; omega

end Gamelib
