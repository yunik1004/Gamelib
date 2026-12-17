import Gamelib.Time.Schedule.Window

namespace Gamelib.Caption

/-- Extend the end first, then move the start earlier. Never cross tick zero.
If reading time does not fit, use the entire permitted interval. -/
def readingWindow (w : Window) (lead linger reading : Nat) : Window :=
  let extra := reading - (w.stop - w.start)
  ⟨w.start - min lead (extra - linger),w.stop + min linger extra,by
    have := w.ordered
    omega⟩

def Within (w : Window) (lead linger : Nat) (out : Window) : Prop :=
  out.start ≤ w.start ∧ w.stop ≤ out.stop ∧
    w.start ≤ out.start + lead ∧ out.stop ≤ w.stop + linger

instance instDecidableWithin (w : Window) (lead linger : Nat) (out : Window) :
    Decidable (Within w lead linger out) := by
  unfold Within
  infer_instance

theorem readingWindow_within (w : Window) (lead linger reading : Nat) :
    Within w lead linger (readingWindow w lead linger reading) := by
  unfold Within readingWindow
  dsimp only
  omega

theorem readingWindow_deficit (w : Window) (lead linger reading : Nat) :
    let out := readingWindow w lead linger reading
    reading - (out.stop - out.start) = reading - (w.stop + linger - (w.start - lead)) := by
  have := w.ordered
  dsimp only [readingWindow]
  omega

/-- Minimize the reading deficit, then display duration, then early display. -/
theorem readingWindow_best (w : Window) (lead linger reading : Nat) {other : Window}
    (ok : Within w lead linger other) :
    let out := readingWindow w lead linger reading
    let span := fun r : Window => r.stop - r.start
    reading - span out ≤ reading - span other ∧
      (reading - span out = reading - span other → span out ≤ span other) ∧
      (span out = span other → other.start ≤ out.start) := by
  have := w.ordered
  unfold Within at ok
  dsimp only [readingWindow]
  omega

end Gamelib.Caption
