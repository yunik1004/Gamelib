import Gamelib.Space.CameraShake.Offsets
import Gamelib.Space.CameraShake.Visibility

/-! Locate the earliest tick when shake hides a subject in a fixed shot. -/

namespace Gamelib.CameraShake
open Motion CameraRig

variable {I : Type} (camera : I) [DecidableEq I] (plan : List (Booking I Point))
variable {Id : Type} (shot : Shot) (targets : List (Target Id)) (panels : List Rect)

/-- Audit the enabled plan at each tick. The unshaken view applies when the
combined offset is zero. A displacement at tick zero can hide a base obstruction. -/
def firstIssue? :=
  Capacity.firstFailure? camera plan fun xs => (issues shot targets panels (mix xs)).isEmpty

theorem firstIssue_spec :
    match firstIssue? camera plan shot targets panels with
    | none => ∀ t, Clear shot targets panels (offset camera plan t)
    | some t => ¬Clear shot targets panels (offset camera plan t) ∧
        ∀ u < t, Clear shot targets panels (offset camera plan u) := by
  have h := Capacity.firstFailure_spec camera plan fun xs =>
    (issues shot targets panels (mix xs)).isEmpty
  unfold firstIssue? offset
  split <;> rename_i e <;> rw [e] at h <;> simpa [issues_empty_iff] using h

/-- The earliest visibility failure, including ticks with no active shake. -/
theorem firstIssue_first :
    Capacity.FirstAt (fun t => ¬Clear shot targets panels (offset camera plan t))
      (firstIssue? camera plan shot targets panels) :=
  (Capacity.firstFailure_first camera plan
    (fun xs => (issues shot targets panels (mix xs)).isEmpty)).congr
    (by simp [offset,issues_empty_iff])

private def firstIssueFast :=
  Capacity.firstFailure? camera plan fun xs => isClear shot targets panels (mix xs)

@[csimp] private theorem firstIssue_fast : @firstIssue? = @firstIssueFast := by
  funext I camera inst plan Id shot targets panels
  simp only [firstIssue?,firstIssueFast,isClear_eq]

end Gamelib.CameraShake
