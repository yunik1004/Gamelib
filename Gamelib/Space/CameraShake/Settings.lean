import Gamelib.Space.CameraShake.Offsets
import Gamelib.Time.Settings.Bookings

/-! Apply changes to the player's shake setting while a schedule runs. -/

namespace Gamelib.CameraShake
open Motion

variable {I : Type} (camera : I) [DecidableEq I] (plan : List (Booking I Point))

/-- Hide all shake while disabled. Enabling restores the current authored offset. -/
def withSettings (initial : Bool) (changes : Timeline Nat Bool) :=
  Booking.selectBy initial changes (fun enabled _ _ => enabled) plan

theorem offset_withSettings (initial : Bool) (changes : Timeline Nat Bool) (t : Nat) :
    offset camera (withSettings plan initial changes) t =
      if Timed.valueAt initial changes t then offset camera plan t else (0,0) := by
  unfold offset withSettings
  rw [Booking.activeAt_selectBy]
  cases Timed.valueAt initial changes t
  · rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
  · rw [List.filter_eq_self.mpr (by simp)]; rfl

/-- With no toggles, the initial setting controls every tick. -/
theorem offset_constant (initial : Bool) (t : Nat) :
    offset camera (withSettings plan initial []) t =
      if initial then offset camera plan t else (0,0) := by
  simp [offset_withSettings, Timed.valueAt]

end Gamelib.CameraShake
