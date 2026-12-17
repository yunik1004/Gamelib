import Gamelib.Space.CameraShake.Settings
import Gamelib.Space.ShakeReview.Basic

/-! Extend camera move checks to all schedules of binary shake settings. -/

namespace Gamelib.CameraShake
open CameraRig Motion

variable {Id I : Type}
variable (camera : I) [DecidableEq I] (plan : List (Booking I Point))
  (w : Window) (first last : Shot)
variable (rig : CameraRig) (targets : List (Target Id)) (panels : List Rect)
  (motion : CameraLimits)

/-- Two successful reviews cover every schedule of binary setting changes. -/
theorem review_withSettings
    (off : (review camera [] w first last rig targets panels motion).passed)
    (on : (review camera plan w first last rig targets panels motion).passed)
    (initial : Bool) (changes : Timeline Nat Bool) :
    (review camera (withSettings plan initial changes) w first last rig targets panels motion).passed := by
  rw [review_iff] at off on ⊢
  refine ⟨on.1,?_,?_,?_,?_⟩
  · rw [offset_withSettings]
    split
    · exact on.2.1
    · exact off.2.1
  · rw [offset_withSettings]
    split
    · exact on.2.2.1
    · exact off.2.2.1
  · intro target mt panel mp t lo hi
    rw [offset_withSettings]
    split
    · exact on.2.2.2.1 target mt panel mp t lo hi
    · exact off.2.2.2.1 target mt panel mp t lo hi
  · intro l m side t lo hi
    unfold gapAt
    rw [offset_withSettings]
    split
    · exact on.2.2.2.2 l m side t lo hi
    · exact off.2.2.2.2 l m side t lo hi

/-- Check every schedule of immediate on/off changes by checking the two
constant settings. A disabled interval hides shake without pausing its clock. -/
def checkAllSettings : Bool :=
  checkMove camera [] w first last rig targets panels motion &&
  checkMove camera plan w first last rig targets panels motion

/-- Two checks suffice for all finite schedules, including changes at the final tick.
The converse uses schedules with no changes, starting off and on respectively. -/
theorem checkAllSettings_iff :
    checkAllSettings camera plan w first last rig targets panels motion ↔
    ∀ (initial : Bool) (changes : Timeline Nat Bool),
      (review camera (withSettings plan initial changes) w first last rig targets panels motion).passed := by
  simp only [checkAllSettings, Bool.and_eq_true, checkMove_eq]
  constructor
  · rintro ⟨off, on⟩
    exact review_withSettings camera plan w first last rig targets panels motion off on
  · intro h
    have off := h false []
    have on := h true []
    have empty (t : Nat) : offset camera [] t = (0,0) := rfl
    simp only [review_iff, SafeMove, gapAt, offset_constant, empty,
      Bool.false_eq_true, ↓reduceIte] at off on ⊢
    exact ⟨off,on⟩

end Gamelib.CameraShake
