module

public import GamelibProofs.RealGeometry
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Exact world-space two-link inverse kinematics over the reals.
A pole selects the side of the bend. A straight limb needs no pole offset. -/

namespace Gamelib.Animation.TwoBone
noncomputable section
open Gamelib.RealGeometry

/-- Positions of the root, intermediate joint and end effector. -/
public structure RealPose where
  root : Point
  joint : Point
  tip : Point

private theorem length_nonneg (x : Point) : 0 ≤ lengthSq x := by
  unfold lengthSq dotReal
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private theorem dot_sub (x y z : Point) : dotReal (x-y) z = dotReal x z - dotReal y z := by
  simp [dotReal]
  ring

private theorem dot_add (x y z : Point) : dotReal (x+y) z = dotReal x z + dotReal y z := by
  simp [dotReal]
  ring

private theorem dot_scale (r : ℝ) (x y : Point) : dotReal (r • x) y = r * dotReal x y := by
  simp [dotReal]
  ring

private theorem length_sub (x y : Point) :
    lengthSq (x-y) = lengthSq x + lengthSq y - 2 * dotReal y x := by
  simp [lengthSq,dotReal]
  ring

public theorem length_add (x y : Point) (r : ℝ) :
    lengthSq (x + r • y) = lengthSq x + r^2 * lengthSq y + 2*r * dotReal x y := by
  simp [lengthSq,dotReal]
  ring

/-- Given squared lengths, select the joint offset toward the pole. The axis
  and pole are relative to the root. Lean defines division by zero as zero,
  so for a coincident target the center is the root and the direction is the
  pole offset. For distinct endpoints the center lies on their common axis. -/
@[expose] public def poleOffset? (a b : ℝ) (axis pole : Point) : Option Point :=
  if lengthSq axis = 0 ∧ a ≠ b then none else
  let center := ((a-b+lengthSq axis)/(2*lengthSq axis)) • axis
  let radius := a - lengthSq center
  if radius < 0 then none else
  if radius = 0 then some center else
  let dir := pole - (dotReal pole axis / lengthSq axis) • axis
  if lengthSq dir = 0 then none else
  some (center + √(radius / lengthSq dir) • dir)

private theorem bend_spec (a b : ℝ) (axis pole joint : Point)
    (h : poleOffset? a b axis pole = some joint) :
    lengthSq joint = a ∧ lengthSq (axis - joint) = b := by
  unfold poleOffset? at h
  split at h
  · contradiction
  rename_i compatible
  let t := (a-b+lengthSq axis)/(2*lengthSq axis)
  let center := t • axis
  let radius := a - lengthSq center
  let dir := pole - (dotReal pole axis / lengthSq axis) • axis
  have axisEq : 2 * dotReal center axis = a - b + lengthSq axis := by
    rw [show center = t • axis from rfl, dot_scale]
    change 2 * (t * lengthSq axis) = _
    by_cases zero : lengthSq axis = 0
    · have eq : a = b := by tauto
      simp [zero,eq]
    unfold t
    field_simp
  dsimp only at h
  split at h
  · contradiction
  rename_i nonneg
  split at h
  · rename_i zero
    cases h
    rw [length_sub]
    change a - lengthSq center = 0 at zero
    change lengthSq center = a ∧ lengthSq axis + lengthSq center - 2 * dotReal center axis = b
    constructor <;> linarith
  split at h
  · contradiction
  rename_i valid
  cases h
  have ortho : dotReal dir axis = 0 := by
    by_cases zero : lengthSq axis = 0
    · unfold lengthSq dotReal at zero
      have x : axis.1 = 0 := by nlinarith [sq_nonneg axis.2.1, sq_nonneg axis.2.2]
      have y : axis.2.1 = 0 := by nlinarith [sq_nonneg axis.1, sq_nonneg axis.2.2]
      have z : axis.2.2 = 0 := by nlinarith [sq_nonneg axis.1, sq_nonneg axis.2.1]
      simp [dotReal,x,y,z]
    unfold dir
    rw [dot_sub,dot_scale]
    change dotReal pole axis - dotReal pole axis / lengthSq axis * lengthSq axis = 0
    rw [div_mul_cancel₀ _ zero,sub_self]
  have dirEq : dotReal center dir = 0 := by
    have comm : dotReal axis dir = dotReal dir axis := by unfold dotReal; ring
    rw [show center = t • axis from rfl, dot_scale,comm,ortho,mul_zero]
  let r := √(radius / lengthSq dir)
  have mag : r^2 * lengthSq dir = radius := by
    rw [Real.sq_sqrt (div_nonneg (le_of_not_gt nonneg) (length_nonneg dir)),
      div_mul_cancel₀ _ valid]
  have left : lengthSq (center + r • dir) = a := by
    rw [length_add,mag,dirEq]
    unfold radius
    ring
  refine ⟨left, ?_⟩
  change lengthSq (axis - (center + r • dir)) = b
  rw [length_sub,left,dot_add,dot_scale r,ortho,mul_zero,add_zero,axisEq]
  ring

/-- Solve for a new joint in the plane through the root, target and pole.
When the target equals the root, equal links fold toward the pole. Return
none if the target is out of reach or a nonzero bend has no direction. -/
@[expose] public def RealPose.solve? (p : RealPose) (target pole : Point) : Option RealPose :=
  (poleOffset? (lengthSq (p.joint - p.root)) (lengthSq (p.tip - p.joint))
    (target - p.root) (pole - p.root)).map fun offset => ⟨p.root,p.root + offset,target⟩

/-- A successful solution preserves both squared link lengths exactly. -/
public theorem RealPose.solve?_spec (p : RealPose) (target pole : Point) {out : RealPose}
    (hit : p.solve? target pole = some out) :
    out.root = p.root ∧ out.tip = target ∧
    lengthSq (out.joint - out.root) = lengthSq (p.joint - p.root) ∧
    lengthSq (out.tip - out.joint) = lengthSq (p.tip - p.joint) := by
  obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨rfl,rfl,?_⟩
  simpa only [add_sub_cancel_left,← sub_sub] using bend_spec _ _ _ _ x h

end
end Gamelib.Animation.TwoBone
