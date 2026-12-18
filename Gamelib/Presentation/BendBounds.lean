import Gamelib.Presentation.PoseBlend
import Gamelib.Core.Radical

/-! Transform symbolic bends and enclose each coordinate before choosing a sample. -/

namespace Gamelib.Animation.TwoBone.Bend

/-- Transform the center as a point and rotate the direction without translation.
The square root stays symbolic. -/
def world (bend : Bend) (pose : Rigid3) : Bend :=
  ⟨pose.point bend.center,pose.rotation.rotate bend.direction,bend.radicand⟩

private theorem atScale_eq (b : Bend) (r : Rat) :
    b.atScale r = b.center + (⟨b.direction.x*r,b.direction.y*r,b.direction.z*r⟩ : Vector3) :=
  rfl

theorem world_atScale (b : Bend) (pose : Rigid3) (r : Rat) :
    (b.world pose).atScale r = pose.point (b.atScale r) := by
  rw [atScale_eq,atScale_eq]
  have zero : pose.rotation.rotate ⟨0,0,0⟩ = ⟨0,0,0⟩ := by
    simpa only [Vector3.sub_eq,Rat.sub_self] using
      pose.rotation.rotate_sub b.direction b.direction
  have lin := pose.rotation.rotate_lerp ⟨0,0,0⟩ b.direction r
  rw [zero] at lin
  simp [Vector3.lerp,Rat.zero_add,Rat.mul_comm r] at lin
  simp only [world,Rigid3.point,Rotation3.rotate_add,lin]
  simp only [Vector3.add_eq,Vector3.mk.injEq]
  grind

/-- The root interval and its projections on all three coordinate axes.
All intervals are closed. -/
structure Bounds where
  root : Interval Rat
  x : Interval Rat
  y : Interval Rat
  z : Interval Rat

def Bounds.contains (box : Bounds) (p : Vector3) : Prop :=
  box.x.contains p.x ∧ box.y.contains p.y ∧ box.z.contains p.z

instance (box : Bounds) (p : Vector3) : Decidable (box.contains p) := by
  unfold Bounds.contains
  infer_instance

private def project (c d : Rat) (s : Interval Rat) : Interval Rat :=
  let a := c + d*s.first
  let b := c + d*s.last
  ⟨min a b,max a b,by simp only [Rat.min_def,Rat.max_def]; grind⟩

private theorem project_contains (c d : Rat) (s : Interval Rat) {r : Rat} (h : s.contains r) :
    (project c d s).contains (c + d*r) := by
  simp only [project,Interval.contains,Rat.min_def,Rat.max_def]
  rcases (Rat.le_total (a := 0) (b := d)) with pos|neg
  · have := Rat.mul_le_mul_of_nonneg_left h.1 pos
    have := Rat.mul_le_mul_of_nonneg_left h.2 pos
    grind
  · have pos : 0 ≤ -d := by grind
    have := Rat.mul_le_mul_of_nonneg_left h.1 pos
    have := Rat.mul_le_mul_of_nonneg_left h.2 pos
    grind

private def enclose (b : Bend) (s : Interval Rat) : Bounds :=
  ⟨s,project b.center.x b.direction.x s,project b.center.y b.direction.y s,
    project b.center.z b.direction.z s⟩

/-- Project the root enclosure onto the three axes, accounting for negative
directions. Precision bounds the root width, so the coordinate widths scale
with the absolute direction components. -/
def bounds? (b : Bend) (precision : Nat) : Option Bounds :=
  match h : Radical.sqrtBounds? b.radicand precision with
  | none => none
  | some p => some (enclose b ⟨p.1,p.2,(Radical.sqrtBounds?_spec h).2.2.2.1⟩)

theorem bounds?_root {b : Bend} {precision : Nat} {box : Bounds}
    (hit : b.bounds? precision = some box) :
    Radical.sqrtBounds? b.radicand precision = some (box.root.first,box.root.last) := by
  unfold bounds? at hit
  split at hit
  · contradiction
  cases hit
  assumption

theorem bounds?_contains {b : Bend} {precision : Nat} {box : Bounds}
    (hit : b.bounds? precision = some box) {r : Rat} (inside : box.root.contains r) :
    box.contains (b.atScale r) := by
  unfold bounds? at hit
  split at hit
  · contradiction
  cases hit
  rw [atScale_eq]
  exact ⟨project_contains _ _ _ inside,project_contains _ _ _ inside,project_contains _ _ _ inside⟩

private theorem project_width (c d : Rat) (s : Interval Rat) {error : Rat}
    (width : s.last - s.first ≤ error) :
    (project c d s).last - (project c d s).first ≤ d.abs * error := by
  have bound := Rat.mul_le_mul_of_nonneg_left width (Rat.abs_nonneg (x := d))
  simp only [project,Rat.min_def,Rat.max_def]
  rcases (Rat.le_total (a := 0) (b := d)) with pos|neg
  · have := Rat.mul_le_mul_of_nonneg_left s.ordered pos
    rw [Rat.abs_of_nonneg pos] at bound ⊢
    grind
  · have := Rat.mul_le_mul_of_nonneg_left s.ordered (show 0 ≤ -d by grind)
    rw [Rat.abs_of_nonpos neg] at bound ⊢
    grind

/-- Each axis contributes at most its absolute coefficient times the root error. -/
theorem bounds?_width {b : Bend} {precision : Nat} {box : Bounds}
    (hit : b.bounds? precision = some box) :
    let error := 1 / (precision : Rat)
    box.x.last - box.x.first ≤ b.direction.x.abs * error ∧
    box.y.last - box.y.first ≤ b.direction.y.abs * error ∧
    box.z.last - box.z.first ≤ b.direction.z.abs * error := by
  have width := (Radical.sqrtBounds?_spec (bounds?_root hit)).2.2.2.2
  unfold bounds? at hit
  split at hit
  · contradiction
  cases hit
  exact ⟨project_width _ _ _ width,project_width _ _ _ width,project_width _ _ _ width⟩

end Gamelib.Animation.TwoBone.Bend
