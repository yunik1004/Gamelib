import GamelibProofs.InverseKinematics
import Gamelib.Core.Radical
import Gamelib.Presentation.PoseBlend

/-! Solve exact real joint positions from a rational animation pose. -/

namespace Gamelib.Radical

/-- The principal real square root lies in the returned interval.
The width is at most the reciprocal of the requested precision. -/
theorem sqrtBounds?_real {x : ℚ} {precision : ℕ} {b : ℚ × ℚ}
    (h : sqrtBounds? x precision = some b) :
    (b.1 : ℝ) ≤ √(x : ℝ) ∧ √(x : ℝ) ≤ (b.2 : ℝ) ∧
      (b.2 : ℝ) - b.1 ≤ 1 / (precision : ℝ) := by
  obtain ⟨lo,lower,upper,le,width⟩ := sqrtBounds?_spec h
  have hi := Rat.le_trans lo le
  have left := Real.sqrt_le_sqrt (show (b.1 : ℝ) * b.1 ≤ (x : ℝ) by exact_mod_cast lower)
  have right := Real.sqrt_le_sqrt (show (x : ℝ) ≤ (b.2 : ℝ) * b.2 by exact_mod_cast upper)
  rw [Real.sqrt_mul_self (by exact_mod_cast lo)] at left
  rw [Real.sqrt_mul_self (by exact_mod_cast hi)] at right
  refine ⟨left,right,?_⟩
  have hw : ((b.2 - b.1 : ℚ) : ℝ) ≤ ((1 / (precision : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr width
  push_cast at hw
  exact hw

end Gamelib.Radical

namespace Gamelib.Animation.TwoBone
open Gamelib.RealGeometry
noncomputable section

/-- Embed a rational point without rounding. -/
def point (v : Vector3) : Point := (v.x, v.y, v.z)

/-- Convert the three joints of a rational pose. -/
def toReal (chain : TwoBone) : RealPose :=
  ⟨point chain.root, point chain.joint, point chain.tip⟩

/-- Lift rational inputs to solve bends that need irrational joint coordinates.
The resulting positions are noncomputable real numbers. -/
def solveReal? (chain : TwoBone) (target pole : Vector3) :=
  chain.toReal.solve? (point target) (point pole)

private theorem length_cast (u v : Vector3) :
    lengthSq (point u - point v) = ((u-v).normSq : ℝ) := by
  simp [lengthSq,dotReal,point,Vector3.normSq,Vector3.sub_eq]

/-- Compare the exact solution with the original rational squared lengths. -/
theorem solveReal?_spec (chain : TwoBone) (target pole : Vector3) {out : RealPose}
    (hit : chain.solveReal? target pole = some out) :
    out.root = point chain.root ∧ out.tip = point target ∧
    lengthSq (out.joint - out.root) = ((chain.joint - chain.root).normSq : ℝ) ∧
    lengthSq (out.tip - out.joint) = ((chain.tip - chain.joint).normSq : ℝ) := by
  rw [← length_cast,← length_cast]
  exact chain.toReal.solve?_spec (point target) (point pole) hit

/-- Interpret the symbolic bend using the nonnegative real square root. -/
def Bend.jointReal (b : Bend) : Point :=
  point b.center + √(b.radicand : ℝ) • point b.direction

theorem Bend.matches_real {b : Bend} {p : Vector3} {sq : ℚ}
    (nonneg : 0 ≤ b.radicand) (h : b.matches p sq) :
    lengthSq (b.jointReal - point p) = (sq : ℝ) := by
  have ortho : dotReal (point b.center - point p) (point b.direction) = 0 := by
    have h' := congrArg (fun q : ℚ => (q : ℝ)) h.2
    simpa [dotReal,point,dot,Vector3.sub_eq] using h'
  have dir : lengthSq (point b.direction) = (b.direction.normSq : ℝ) := by
    simp [lengthSq,dotReal,point,Vector3.normSq]
  rw [jointReal,add_sub_right_comm,length_add,length_cast,dir,ortho,
    Real.sq_sqrt (by exact_mod_cast nonneg),mul_zero,add_zero]
  exact_mod_cast h.1

/-- A symbolic solution has the prescribed squared distance from both endpoints. -/
theorem solveRadical?_real {chain : TwoBone} {target pole : Vector3} {b : Bend}
    (h : chain.solveRadical? target pole = some b) :
    lengthSq (b.jointReal - point chain.root) = ((chain.joint - chain.root).normSq : ℝ) ∧
    lengthSq (b.jointReal - point target) = ((chain.tip - chain.joint).normSq : ℝ) := by
  obtain ⟨nonneg,a,c⟩ := solveRadical?_spec h
  exact ⟨Bend.matches_real nonneg a,Bend.matches_real nonneg c⟩

end
end Gamelib.Animation.TwoBone
