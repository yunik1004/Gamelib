import Gamelib.Physics.BodyConstraints
import Gamelib.Core.Memo

/-! Integrate free rigid bodies with isotropic inertia and project linked anchors. -/

namespace Gamelib.Motion

/-- World-space velocity and angular velocity with inverse mass and isotropic
inverse inertia. Zero inverse values lock the corresponding degree of freedom. -/
structure DynamicBody where
  pose : Rigid3 := {}
  velocity : Vector3 := ⟨0,0,0⟩
  spin : Vector3 := ⟨0,0,0⟩
  inverseMass : Rat := 1
  inverseInertia : Rat := 1
  valid : 0 ≤ inverseMass ∧ 0 ≤ inverseInertia := by decide +kernel
  deriving Repr, DecidableEq

namespace DynamicBody

private def scale (v : Vector3) (r : Rat) : Vector3 := ⟨v.x*r,v.y*r,v.z*r⟩

private def cross (a b : Vector3) : Vector3 :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

/-- Apply an impulse at a world-space point. An impulse through the center
of mass changes no angular momentum. -/
def impulse (body : DynamicBody) (atPoint force : Vector3) : DynamicBody :=
  {body with
    velocity := body.velocity + scale force body.inverseMass
    spin := body.spin + scale (cross (atPoint - body.pose.position) force) body.inverseInertia}

theorem impulse_center (b : DynamicBody) (j : Vector3) :
    (b.impulse b.pose.position j).spin = b.spin := by
  simp [impulse,cross,scale,Vector3.sub_eq,Vector3.add_eq,Rat.sub_self,Rat.add_zero]

/-- One semi-implicit step. Kick by the force over the elapsed interval, then
drift with the updated velocity. The rotation uses the rational quaternion
increment (1, spin * dt / 2), a first-order angular integrator. -/
def advance (b : DynamicBody) (elapsed : Rat) (force atPoint : Vector3) : DynamicBody :=
  if elapsed ≤ 0 then b else
  let next := b.impulse atPoint (scale force elapsed)
  let position := if b.inverseMass = 0 then b.pose.position
    else b.pose.position + scale next.velocity elapsed
  let v := scale next.spin (elapsed/2)
  let rotation := if b.inverseInertia = 0 then b.pose.rotation
    else ((Rotation3.ofQuaternion ⟨1,v.x,v.y,v.z⟩).getD .identity).compose b.pose.rotation
  {next with pose := ⟨position,rotation⟩}

theorem advance_locked (b : DynamicBody) (elapsed : Rat) (force atPoint : Vector3)
    (fixed : b.inverseMass = 0) (locked : b.inverseInertia = 0) :
    (b.advance elapsed force atPoint).pose = b.pose := by
  unfold advance
  split <;> rfl

private def shift (b : DynamicBody) (d : Vector3) (w : Rat) : DynamicBody :=
  {b with pose.position := b.pose.position + scale d w}

/-- Project a pin joint by translating each body in proportion to its inverse
mass. Preserve velocities and orientations. Two locked positions stay fixed. -/
def pin (a b : DynamicBody) (u v : Vector3) : DynamicBody × DynamicBody :=
  let total := a.inverseMass + b.inverseMass
  if total = 0 then (a,b) else
  let gap := b.pose.point v - a.pose.point u
  let share := a.inverseMass / total
  (shift a gap share,shift b gap (share-1))

theorem pin_exact (a b : DynamicBody) (u v : Vector3)
    (movable : a.inverseMass + b.inverseMass ≠ 0) :
    (pin a b u v).1.pose.point u = (pin a b u v).2.pose.point v := by
  simp only [pin,movable,↓reduceIte,shift,scale,Rigid3.point,Vector3.sub_eq,
    Vector3.add_eq,Vector3.mk.injEq]
  grind

end DynamicBody

/-- A positional joint connecting two distinct bodies at local anchors. -/
structure Pin (K : Type) where
  a : K
  b : K
  u : Vector3
  v : Vector3
  different : a ≠ b := by decide

namespace Pin
variable {K : Type} [DecidableEq K]

/-- Apply one pin to a configuration. Later pins can displace either endpoint. -/
@[noinline] def project (p : Pin K) (bodies : K → DynamicBody) : Memoized K DynamicBody :=
  let pair := DynamicBody.pin (bodies p.a) (bodies p.b) p.u p.v
  ⟨fun k => if k = p.a then pair.1 else if k = p.b then pair.2 else bodies k⟩

def holds (p : Pin K) (bodies : K → DynamicBody) : Bool :=
  (bodies p.a).pose.point p.u == (bodies p.b).pose.point p.v

theorem project_holds (p : Pin K) (bodies : K → DynamicBody)
    (movable : (bodies p.a).inverseMass + (bodies p.b).inverseMass ≠ 0) :
    p.holds (p.project bodies).run := by
  simp [holds,project,Ne.symm p.different,DynamicBody.pin_exact _ _ _ _ movable]

/-- Run ordered projection passes, then check the entire configuration.
Failure also covers a projection sequence that has not converged. -/
def solve? (pins : List (Pin K)) (bodies : K → DynamicBody) (passes : Nat) :=
  let out := (Nat.repeat (fun state : Memoized K DynamicBody =>
    pins.foldl (fun bs p => p.project bs.run) state) passes ⟨bodies⟩).run
  if pins.all (·.holds out) then some out else none

theorem solve?_spec (pins : List (Pin K)) (bodies : K → DynamicBody) (passes : Nat)
    {out : K → DynamicBody} (hit : solve? pins bodies passes = some out) :
    ∀ p ∈ pins, p.holds out := by
  unfold solve? at hit
  dsimp only at hit
  split at hit
  · cases hit
    exact List.all_eq_true.mp (by assumption)
  contradiction

end Pin
end Gamelib.Motion
