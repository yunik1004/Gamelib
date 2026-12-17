import Gamelib.Physics.Motion

/-! Convert integer points between local and world coordinates using quarter turns. -/

namespace Gamelib.Motion

inductive Rotation where
  | identity | left | half | right
  deriving Repr, DecidableEq

def Rotation.apply (r : Rotation) (p : Point) : Point :=
  match r with
  | .identity => p
  | .left => (-p.2,p.1)
  | .half => (-p.1,-p.2)
  | .right => (p.2,-p.1)

def Rotation.inverse : Rotation → Rotation
  | .left => .right
  | .right => .left
  | r => r

structure Frame where
  origin : Point
  rotation : Rotation

def Frame.world (f : Frame) (p : Point) : Point :=
  let q := f.rotation.apply p
  (f.origin.1 + q.1, f.origin.2 + q.2)

def Frame.localPoint (f : Frame) (p : Point) :=
  f.rotation.inverse.apply (p.1 - f.origin.1,p.2 - f.origin.2)

theorem Frame.roundTrip (f : Frame) (p : Point) : f.localPoint (f.world p) = p := by
  cases f with
  | mk origin r => cases r <;> apply Prod.ext <;> simp [localPoint,world,Rotation.inverse,Rotation.apply] <;> omega

/-- Convert a world point to local coordinates and back without rounding. -/
theorem Frame.world_localPoint (f : Frame) (p : Point) : f.world (f.localPoint p) = p := by
  cases f with
  | mk origin r =>
    cases r <;> apply Prod.ext <;> simp [world,localPoint,Rotation.inverse,Rotation.apply] <;> omega

end Gamelib.Motion
