import Gamelib.Physics.BodyDynamics
import Gamelib.Core.Linear

/-! Advance angular momentum and solve coupled velocity constraints at local anchors. -/

namespace Gamelib.Motion

/-- Symmetric inverse inertia in body coordinates. Sylvester's criterion
requires all three leading principal minors to be positive. -/
structure InverseTensor where
  xx : Rat := 1
  yy : Rat := 1
  zz : Rat := 1
  xy : Rat := 0
  xz : Rat := 0
  yz : Rat := 0
  positive : 0 < xx ∧ 0 < xx*yy-xy*xy ∧
    0 < xx*yy*zz+2*xy*xz*yz-xx*yz*yz-yy*xz*xz-zz*xy*xy := by decide +kernel
  deriving Repr, DecidableEq

def InverseTensor.apply (m : InverseTensor) (v : Vector3) : Vector3 :=
  ⟨m.xx*v.x + m.xy*v.y + m.xz*v.z,
   m.xy*v.x + m.yy*v.y + m.yz*v.z,
   m.xz*v.x + m.yz*v.y + m.zz*v.z⟩

/-- Store angular momentum in world space so that torque-free motion keeps
it fixed as the body rotates. Use none to lock rotation and zero inverse mass
to lock translation. -/
structure TensorBody where
  pose : Rigid3 := {}
  velocity : Vector3 := ⟨0,0,0⟩
  momentum : Vector3 := ⟨0,0,0⟩
  inverseMass : Rat := 1
  inertia : Option InverseTensor := some {}
  nonneg : 0 ≤ inverseMass := by decide +kernel
  deriving Repr, DecidableEq

private def mulV (v : Vector3) (s : Rat) : Vector3 := ⟨v.x*s,v.y*s,v.z*s⟩
private def crossV (a b : Vector3) : Vector3 :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

namespace TensorBody

/-- Apply the body tensor in its own frame, then rotate back to world space. -/
def spin (b : TensorBody) : Vector3 :=
  match b.inertia with
  | none => ⟨0,0,0⟩
  | some m =>
    let r := b.pose.rotation
    r.rotate (m.apply (r.inverse.rotate b.momentum))

/-- World velocity of a local anchor. -/
def speed (b : TensorBody) (anchor : Vector3) : Vector3 :=
  (if b.inverseMass = 0 then ⟨0,0,0⟩ else b.velocity) +
    crossV b.spin (b.pose.rotation.rotate anchor)

/-- Apply a pure world angular impulse, leaving the linear velocity fixed. -/
def twist (b : TensorBody) (torqueImpulse : Vector3) : TensorBody :=
  if b.inertia.isNone then b else {b with momentum := b.momentum + torqueImpulse}

/-- Apply a world impulse at a body-local anchor. -/
def kick (b : TensorBody) (anchor j : Vector3) : TensorBody :=
  {b with
   velocity := b.velocity + mulV j b.inverseMass
   momentum := if b.inertia.isNone then b.momentum
     else b.momentum + crossV (b.pose.rotation.rotate anchor) j}

/-- Kick then drift with a first-order quaternion update. Nonpositive time
leaves the body unchanged. The force uses world axes and a local anchor. -/
def advance (b : TensorBody) (dt : Rat) (anchor force : Vector3) : TensorBody :=
  if dt ≤ 0 then b else
  let c := b.kick anchor (mulV force dt)
  let w := mulV c.spin (dt/2)
  let r := (Rotation3.ofQuaternion ⟨1,w.x,w.y,w.z⟩).getD .identity
  {c with pose := {
    position := if b.inverseMass = 0 then b.pose.position
      else b.pose.position + mulV c.velocity dt
    rotation := if b.inertia.isNone then b.pose.rotation else r.compose b.pose.rotation }}

theorem free_momentum (b : TensorBody) (dt : Rat) (anchor : Vector3) :
    (b.advance dt anchor ⟨0,0,0⟩).momentum = b.momentum := by
  unfold advance
  split
  · rfl
  simp [kick,mulV,crossV,Vector3.add_eq,Rat.zero_mul,Rat.mul_zero,Rat.sub_self,Rat.add_zero]

end TensorBody

/-- Constrain the projected relative velocity of two anchor points along
a world axis. Use three basis axes for a ball joint, or a nonzero target
for a motor or positional bias. Set angular to constrain relative spin
along the axis and ignore the anchors. A hinge uses three anchor rows
and two angular rows perpendicular to its free axis. -/
structure AxisJoint (K : Type) extends Pin K where
  axis : Vector3
  target : Rat := 0
  angular : Bool := false

namespace AxisJoint
variable {K : Type} [DecidableEq K]

def rate (j : AxisJoint K) (bs : K → TensorBody) :=
  let d := if j.angular then (bs j.a).spin - (bs j.b).spin
    else (bs j.a).speed j.u - (bs j.b).speed j.v
  j.axis.x*d.x + j.axis.y*d.y + j.axis.z*d.z

def push (j : AxisJoint K) (bs : K → TensorBody) (s : Rat) : Memoized K TensorBody :=
  let applyImpulse := fun (body : TensorBody) anchor impulse =>
    if j.angular then body.twist impulse else body.kick anchor impulse
  let a := applyImpulse (bs j.a) j.u (mulV j.axis s)
  let b := applyImpulse (bs j.b) j.v (mulV j.axis (-s))
  ⟨fun k => if k = j.a then a else if k = j.b then b else bs k⟩

/-- Build the full impulse response matrix. Solve for simultaneous impulses
and recheck every target. Singular systems, including redundant rows, fail. -/
def solve? (joints : List (AxisJoint K)) (bs : K → TensorBody) : Option (K → TensorBody) := do
  let probes := joints.map (fun j => j.push bs 1)
  let rows := joints.toArray.map fun j =>
    let start := j.rate bs
    (probes.toArray.map fun c => j.rate c.run - start).push (j.target-start)
  let weights ← Linear.solve rows
  let out := (joints.zip weights.toList).foldl (fun (c : Memoized K TensorBody) (j,w) =>
    j.push c.run (w[0]?.getD 0)) ⟨bs⟩
  if joints.all (fun j => j.rate out.run == j.target) then some out.run else none

theorem solve?_spec (joints : List (AxisJoint K)) (bs : K → TensorBody)
    {out : K → TensorBody} (h : solve? joints bs = some out) :
    ∀ j ∈ joints, j.rate out = j.target := by
  unfold solve? at h
  dsimp only at h
  simp only [bind,Option.bind] at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · cases h
    simp_all [List.all_eq_true]
  contradiction

end AxisJoint
end Gamelib.Motion
