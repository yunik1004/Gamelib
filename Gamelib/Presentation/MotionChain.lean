import Gamelib.Space.Rigid

/-! Forward kinematics and finite inverse kinematics with local joint limits. -/

namespace Gamelib.Animation.MotionChain

/-- A bone rotates about its base. The tip offset and probe axis are local.
For a unit axis, squared displacement limits 0, 2 and 4 allow a swing of
zero, ninety and 180 degrees. Twist about the probe leaves it unchanged. -/
structure Link (B : Type) where
  bone : B
  offset : Vector3
  probe : Vector3 := ⟨1,0,0⟩
  maxSwingSq : Rat := 4
  deriving Repr, DecidableEq

variable {B C : Type}

/-- Compare the rotated probe with its bind direction in the parent's frame. -/
def Link.allows (link : Link B) (rotation : Rotation3) : Bool :=
  (rotation.rotate link.probe - link.probe).normSq ≤ link.maxSwingSq

/-- Walk from root to tip. Each rotation also moves every subsequent bone. -/
def tip (chain : List (Link B)) (root : Rigid3) (pose : B → Rotation3) : Rigid3 :=
  chain.foldl (fun parent link =>
    let r := pose link.bone
    parent.compose ⟨r.rotate link.offset,r⟩) root

theorem tip_append (a b : List (Link B)) (root : Rigid3) (pose : B → Rotation3) :
    tip (a ++ b) root pose = tip b (tip a root pose) pose :=
  List.foldl_append

variable (chain : List (Link B)) (root : Rigid3) (target : Vector3)
  (toleranceSq : Rat) (pose : C → B → Rotation3)

/-- Test every swing limit and the squared world-space error at the tip. -/
def reaches (candidate : C) : Bool :=
  chain.all (fun link => link.allows (pose candidate link.bone)) &&
    ((tip chain root (pose candidate)).position - target).normSq ≤ toleranceSq

/-- First legal pose in the caller's search order. Failure rules out only
the supplied candidates. A negative squared tolerance admits no pose. -/
def solve? (candidates : List C) :=
  candidates.find? (reaches chain root target toleranceSq pose)

theorem solve?_none_iff (candidates : List C) :
    solve? chain root target toleranceSq pose candidates = none ↔
      ∀ c ∈ candidates, reaches chain root target toleranceSq pose c = false := by
  simp [solve?,List.find?_eq_none]

theorem solve?_spec {candidates : List C} {c : C}
    (hit : solve? chain root target toleranceSq pose candidates = some c) :
    c ∈ candidates ∧ (∀ link ∈ chain, link.allows (pose c link.bone)) ∧
    ((tip chain root (pose c)).position - target).normSq ≤ toleranceSq := by
  exact ⟨List.mem_of_find?_eq_some hit,by simpa [reaches] using List.find?_some hit⟩

/-- Root motion expressed in the earlier root's frame, suitable for replay
from a different starting transform. -/
def rootDelta (before after : Rigid3) := after.relativeTo before

theorem rootDelta_point (before after : Rigid3) (v : Vector3) :
    (before.compose (rootDelta before after)).point v = after.point v :=
  Rigid3.relativeTo_point after before v

end Gamelib.Animation.MotionChain
