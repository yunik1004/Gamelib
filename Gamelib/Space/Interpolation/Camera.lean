import Gamelib.Space.Interpolation.Geometry
import Gamelib.Space.Zoom.Projection

/-! Project world rectangles and check camera transitions against overlays. -/

namespace Gamelib.CameraRig

/-- Interpolate the projected edges of a fixed world rectangle between shots. -/
def Shot.transition (first last : Shot) (world : Rect) : Tween :=
  ⟨first.projectBox world,last.projectBox world⟩

structure Obstruction (Id : Type) where
  target : Target Id
  overlay : Rect
  span : Exposure
  deriving Repr, DecidableEq

variable {Id : Type} (first last : Shot) (targets : List (Target Id)) (overlays : List Rect)

/-- Report all occlusions during the open transition, in subject then overlay order. -/
def Shot.obstructions : List (Obstruction Id) :=
  targets.flatMap fun subject =>
    let path := first.transition last subject.world
    overlays.filterMap fun panel =>
      (path.overlap (.fixed panel)).map (Obstruction.mk subject panel)

theorem Shot.mem_obstructions (o : Obstruction Id) :
    o ∈ first.obstructions last targets overlays ↔
      o.target ∈ targets ∧ o.overlay ∈ overlays ∧
      (first.transition last o.target.world).overlap (.fixed o.overlay) = some o.span := by
  cases o
  simp [obstructions,List.mem_flatMap,List.mem_filterMap,Option.map_eq_some_iff,and_assoc,
    and_left_comm,and_comm]

theorem Shot.obstructions_iff (subject : Target Id) (panel : Rect) (t : Rat) :
    (∃ span, ⟨subject,panel,span⟩ ∈ first.obstructions last targets overlays ∧ span.During t) ↔
      subject ∈ targets ∧ panel ∈ overlays ∧ (0 < t ∧ t < 1) ∧
      ((first.transition last subject.world).sample t).Overlaps (.ofRect panel) := by
  simp only [mem_obstructions]
  have h := (first.transition last subject.world).overlap_iff (.fixed panel) t
  rw [Tween.sample_fixed] at h
  rw [← h]
  grind

theorem Shot.obstructions_empty_iff :
    first.obstructions last targets overlays = [] ↔
      ∀ subject ∈ targets, ∀ panel ∈ overlays, ∀ t : Rat, 0 < t → t < 1 →
        ¬((first.transition last subject.world).sample t).Overlaps (.ofRect panel) := by
  simp only [obstructions,List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff,
    Option.map_eq_none_iff,Tween.overlap_none_iff,Tween.sample_fixed]

/-- Verify both endpoint placements and HUD clearance between them. -/
def checkTransition (rig : CameraRig) : Bool :=
  first.check rig targets overlays && last.check rig targets overlays &&
    (first.obstructions last targets overlays).isEmpty

theorem checkTransition_iff (rig : CameraRig) :
    rig.checkTransition first last targets overlays ↔
      first.Valid rig targets overlays ∧ last.Valid rig targets overlays ∧
      ∀ subject ∈ targets, ∀ panel ∈ overlays, ∀ t : Rat, 0 < t → t < 1 →
        ¬((first.transition last subject.world).sample t).Overlaps (.ofRect panel) := by
  simp only [checkTransition,Bool.and_eq_true,Shot.check_iff,List.isEmpty_iff,
    Shot.obstructions_empty_iff,and_assoc]

-- Stop at the first obstruction without constructing the diagnostic list.
private def checkTransitionFast (rig : CameraRig) : Bool :=
  first.check rig targets overlays && last.check rig targets overlays &&
    targets.all fun subject =>
      let path := first.transition last subject.world
      overlays.all fun panel => (path.overlap (.fixed panel)).isNone

@[csimp] private theorem checkTransition_fast : @checkTransition = @checkTransitionFast := by
  funext Id first last targets overlays rig
  apply Bool.eq_iff_iff.mpr
  simp only [checkTransition_iff,checkTransitionFast,Bool.and_eq_true,Shot.check_iff,
    List.all_eq_true,Option.isNone_iff_eq_none,Tween.overlap_none_iff,Tween.sample_fixed,and_assoc]

end Gamelib.CameraRig
