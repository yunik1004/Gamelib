import Gamelib.Time.Schedule.Window

/-! Repeat a window after an optional introduction. -/

namespace Gamelib

/-- Play the intro once, then repeat the half-open window in local ticks. -/
def Window.loopTick (w : Window) (t : Nat) : Nat :=
  if t < w.start then t else w.start + (t - w.start) % (w.stop - w.start)

theorem Window.loopTick_first (w : Window) {t : Nat} (h : t < w.stop) :
    w.loopTick t = t := by
  unfold loopTick
  split
  · rfl
  rw [Nat.mod_eq_of_lt (show t - w.start < w.stop - w.start by omega)]
  omega

theorem Window.loopTick_active (w : Window) {t : Nat} (h : w.start ≤ t) :
    w.active (w.loopTick t) = true := by
  have := w.ordered
  have hm := Nat.mod_lt (t - w.start) (show 0 < w.stop - w.start by omega)
  simp [active,loopTick,Nat.not_lt.mpr h]
  omega

theorem Window.loopTick_lt (w : Window) (t : Nat) : w.loopTick t < w.stop := by
  by_cases h : t < w.stop
  · rwa [w.loopTick_first h]
  have := w.ordered
  have ha := w.loopTick_active (t := t) (by omega)
  simp [active] at ha
  exact ha.2

/-- A wrapped position suffices to resume playback by any elapsed delta. -/
theorem Window.loopTick_add (w : Window) (t delta : Nat) :
    w.loopTick (w.loopTick t + delta) = w.loopTick (t + delta) := by
  by_cases h : t < w.start
  · have := w.ordered
    rw [w.loopTick_first (t := t) (by omega)]
  have he : t + delta - w.start = t - w.start + delta := by omega
  simp only [loopTick,ite_eq_right h,ite_eq_right (show ¬ t + delta < w.start by omega),he]
  rw [ite_eq_right (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,Nat.mod_add_mod]

theorem Window.loopTick_period (w : Window) {t : Nat} (h : w.start ≤ t) :
    w.loopTick (t + (w.stop - w.start)) = w.loopTick t := by
  have he : t + (w.stop - w.start) - w.start = t - w.start + (w.stop - w.start) := by omega
  simp [loopTick,Nat.not_lt.mpr h,show ¬ t + (w.stop - w.start) < w.start by omega,he]

end Gamelib
