import Gamelib.Space.Zoom
import Gamelib.Space.Interpolation.Camera

/-! Check camera moves and authored paths against motion limits, subject
visibility and fixed overlays. -/

namespace Gamelib.CameraRig

/-- Inclusive per-transition limits in world units and pixels per world unit. -/
structure CameraLimits where
  pan : Option Rat := none
  zoomChange : Option Rat := none
  deriving Repr, DecidableEq

variable {Id : Type} (rig : CameraRig) (targets : List (Target Id)) (overlays : List Rect)
  (limits : CameraLimits)

def SafeLeg (a b : Shot) : Prop :=
  (∀ d ∈ limits.pan, a.panDistance b ≤ d) ∧
  (∀ d ∈ limits.zoomChange, b.zoom.distance a.zoom.value ≤ d) ∧
  a.Valid rig targets overlays ∧ b.Valid rig targets overlays ∧
  ∀ subject ∈ targets, ∀ panel ∈ overlays, ∀ t : Rat, 0 < t → t < 1 →
    ¬((a.transition b subject.world).sample t).Overlaps (.ofRect panel)

def checkLeg (a b : Shot) : Bool :=
  limits.pan.all (fun d => a.panDistance b ≤ d) &&
  limits.zoomChange.all (fun d => b.zoom.distance a.zoom.value ≤ d) &&
  rig.checkTransition a b targets overlays

theorem checkLeg_iff (a b : Shot) :
    rig.checkLeg targets overlays limits a b ↔ rig.SafeLeg targets overlays limits a b := by
  simp [checkLeg,SafeLeg,checkTransition_iff,and_assoc,Option.all_eq_true]

/-- The path lists arrivals, excluding the initial shot. -/
def SafePath (last : Shot) : Shot → List Shot → Prop
  | first, [] => first = last ∧ first.Valid rig targets overlays
  | first, next::rest => rig.SafeLeg targets overlays limits first next ∧
      SafePath last next rest

theorem SafePath.endpoints {first last : Shot} {path : List Shot}
    (safe : rig.SafePath targets overlays limits last first path) :
    first.Valid rig targets overlays ∧ last.Valid rig targets overlays := by
  induction path generalizing first with
  | nil =>
    obtain ⟨rfl,valid⟩ := safe
    exact ⟨valid,valid⟩
  | cons next rest ih => exact ⟨safe.1.2.2.1,(ih safe.2).2⟩

theorem SafePath.valid {first last : Shot} {path : List Shot}
    (safe : rig.SafePath targets overlays limits last first path) :
    ∀ s ∈ path, s.Valid rig targets overlays := by
  induction path generalizing first with
  | nil => simp
  | cons next rest ih =>
    exact List.forall_mem_cons.mpr ⟨safe.1.2.2.2.1,ih safe.2⟩

/-- Check the supplied arrivals in order, stopping at the first unsafe leg.
The list excludes the initial shot and must end at `last`. An empty path
requires a valid initial shot equal to `last`. -/
def checkPath (first last : Shot) (path : List Shot) : Bool :=
  match path with
  | [] => first == last && first.check rig targets overlays
  | next :: rest =>
    if rig.checkLeg targets overlays limits first next then
      checkPath next last rest
    else false

theorem checkPath_iff (first last : Shot) (path : List Shot) :
    rig.checkPath targets overlays limits first last path ↔
      rig.SafePath targets overlays limits last first path := by
  induction path generalizing first with
  | nil => simp [checkPath, SafePath, Shot.check_iff]
  | cons next rest ih =>
    by_cases h : rig.checkLeg targets overlays limits first next <;>
      simp [checkPath, SafePath, ← checkLeg_iff, h, ih]

end Gamelib.CameraRig
