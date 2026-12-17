import Gamelib.Space.CameraShake.Audit
import Gamelib.Space.CameraShake.Settings

/-! Find the first visibility failure and apply player settings to a shake schedule. -/

namespace Gamelib.CameraShake
open Motion CameraRig

variable {I : Type} (camera : I) [DecidableEq I] (plan : List (Booking I Point))
variable {Id : Type} (shot : Shot) (targets : List (Target Id)) (panels : List Rect)

/-- Earliest tick at which some setting schedule can hide a subject in a fixed shot.
A blocked unshaken view fails at tick zero even if the first displacement clears it.
Otherwise only the enabled plan can fail. -/
def firstSettingIssue? : Option Nat :=
  if isClear shot targets panels (0,0) then firstIssue? camera plan shot targets panels
  else some 0

/-- Every earlier tick is clear for both initial settings and all finite toggle
schedules. A constant setting witnesses the earliest possible failure. -/
theorem firstSettingIssue_first :
    Capacity.FirstAt (fun t => ∃ (initial : Bool) (changes : Timeline Nat Bool),
      ¬Clear shot targets panels (offset camera (withSettings plan initial changes) t))
      (firstSettingIssue? camera plan shot targets panels) := by
  unfold firstSettingIssue?
  split
  · rename_i base
    rw [isClear_iff] at base
    apply (firstIssue_first camera plan shot targets panels).congr
    intro t
    constructor
    · intro bad
      exact ⟨true, [], by simpa [offset_constant] using bad⟩
    · rintro ⟨initial, changes, bad⟩
      rw [offset_withSettings] at bad
      split at bad
      · exact bad
      · exact False.elim (bad base)
  · rename_i bad
    rw [isClear_iff] at bad
    exact ⟨⟨false, [], by simpa [offset_constant] using bad⟩,
      fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩

/-- No reported issue means the shot stays clear at every tick under every schedule. -/
theorem firstSettingIssue_none_iff :
    firstSettingIssue? camera plan shot targets panels = none ↔
      ∀ (initial : Bool) (changes : Timeline Nat Bool) (t : Nat),
        Clear shot targets panels (offset camera (withSettings plan initial changes) t) := by
  have h := firstSettingIssue_first camera plan shot targets panels
  constructor
  · intro none initial changes t
    rw [none] at h
    exact Classical.byContradiction fun bad => h t ⟨initial, changes, bad⟩
  · intro clear
    apply h.unique
    rintro t ⟨initial, changes, bad⟩
    exact bad (clear initial changes t)

end Gamelib.CameraShake
