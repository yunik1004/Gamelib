import Gamelib.Space.Rotation

namespace Gamelib

namespace Vector3

instance : Add Vector3 := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩⟩
instance : Sub Vector3 := ⟨fun a b => ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩⟩
instance : Neg Vector3 := ⟨fun a => ⟨-a.x,-a.y,-a.z⟩⟩

theorem add_eq (a b : Vector3) : a + b = ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩ := rfl
theorem sub_eq (a b : Vector3) : a - b = ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩ := rfl
theorem neg_eq (a : Vector3) : -a = ⟨-a.x,-a.y,-a.z⟩ := rfl

theorem add_assoc (a b c : Vector3) : a + b + c = a + (b + c) := by
  cases a; cases b; cases c
  simp [Vector3.add_eq,Rat.add_assoc]

theorem add_cancel (a b : Vector3) : a + b + -b = a := by
  cases a; cases b
  simp only [Vector3.add_eq,Vector3.neg_eq,Vector3.mk.injEq]
  grind

theorem offset (a b c : Vector3) : (a + c) - (b + c) = a - b := by
  cases a; cases b; cases c
  simp only [Vector3.add_eq,Vector3.sub_eq,Vector3.mk.injEq]
  grind

/-- Linear interpolation with a shared rational parameter. Values outside
the unit interval extrapolate. -/
def lerp (a b : Vector3) (t : Rat) : Vector3 :=
  ⟨(1-t)*a.x+t*b.x,(1-t)*a.y+t*b.y,(1-t)*a.z+t*b.z⟩

theorem lerp_zero (a b : Vector3) : a.lerp b 0 = a := by
  cases a
  simp only [lerp,mk.injEq]
  grind

theorem lerp_one (a b : Vector3) : a.lerp b 1 = b := by
  cases b
  simp only [lerp,mk.injEq]
  grind

theorem lerp_self (a : Vector3) (t : Rat) : a.lerp a t = a := by
  cases a
  simp only [lerp,mk.injEq]
  grind

theorem lerp_add (a b c d : Vector3) (t : Rat) :
    (a+b).lerp (c+d) t = a.lerp c t + b.lerp d t := by
  simp only [lerp,add_eq,mk.injEq]
  grind

theorem lerp_sub (a b c d : Vector3) (t : Rat) :
    (a-b).lerp (c-d) t = a.lerp c t - b.lerp d t := by
  simp only [lerp,sub_eq,mk.injEq]
  grind

/-- The squared length along a segment never exceeds a common endpoint bound. -/
theorem lerp_normSq_le (a b : Vector3) {t bound : Rat} (lo : 0 ≤ t) (hi : t ≤ 1)
    (left : a.normSq ≤ bound) (right : b.normSq ≤ bound) :
    (a.lerp b t).normSq ≤ bound := by
  have eq : (a.lerp b t).normSq =
      (1-t)*a.normSq + t*b.normSq - t*(1-t)*(a-b).normSq := by
    simp only [normSq,lerp,sub_eq]
    grind
  have sq (x : Rat) : 0 ≤ x*x := by
    rcases (show 0 ≤ x ∨ x ≤ 0 from Rat.le_total) with h|h
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -x := by grind
      have := Rat.mul_nonneg h' h'; grind
  have pos : 0 ≤ (a-b).normSq := Rat.add_nonneg (Rat.add_nonneg (sq _) (sq _)) (sq _)
  have rev : 0 ≤ 1-t := by grind
  have := Rat.mul_nonneg (Rat.mul_nonneg lo rev) pos
  have l := Rat.mul_le_mul_of_nonneg_left left rev
  have r := Rat.mul_le_mul_of_nonneg_left right lo
  rw [eq]
  grind

end Vector3

namespace Rotation3

theorem rotate_add (r : Rotation3) (a b : Vector3) :
    r.rotate (a + b) = r.rotate a + r.rotate b := by
  simp only [rotate,Quaternion.vector,Quaternion.scale,Quaternion.mul,Quaternion.conj,
    Quaternion.pure,Vector3.add_eq,Vector3.mk.injEq]
  grind

theorem rotate_sub (r : Rotation3) (a b : Vector3) :
    r.rotate (a - b) = r.rotate a - r.rotate b := by
  simp only [rotate,Quaternion.vector,Quaternion.scale,Quaternion.mul,Quaternion.conj,
    Quaternion.pure,Vector3.sub_eq,Vector3.mk.injEq]
  grind

theorem rotate_inverse (r : Rotation3) (v : Vector3) :
    r.rotate (r.inverse.rotate v) = v := by
  have eq : r.inverse.inverse = r := by
    cases r with
    | mk q pos =>
      cases q
      simp only [inverse,Quaternion.conj,Rotation3.mk.injEq,Quaternion.mk.injEq]
      grind
  simpa only [eq] using r.inverse.inverse_rotate v

theorem identity_rotate (v : Vector3) : identity.rotate v = v := by
  have eq : identity.q.normSq⁻¹ = 1 := by decide +kernel
  cases v
  rw [rotate,eq]
  simp only [identity,Quaternion.vector,Quaternion.scale,Quaternion.mul,
    Quaternion.conj,Quaternion.pure,Vector3.mk.injEq]
  grind

theorem rotate_lerp (r : Rotation3) (a b : Vector3) (t : Rat) :
    r.rotate (a.lerp b t) = (r.rotate a).lerp (r.rotate b) t := by
  simp only [rotate,Quaternion.vector,Quaternion.scale,Quaternion.mul,Quaternion.conj,
    Quaternion.pure,Vector3.lerp,Vector3.mk.injEq]
  grind

end Rotation3

/-- A rigid local-to-parent transform. The position is the image of the origin. -/
structure Rigid3 where
  position : Vector3 := ⟨0,0,0⟩
  rotation : Rotation3 := .identity
  deriving Repr, DecidableEq

namespace Rigid3

def point (r : Rigid3) (v : Vector3) := r.rotation.rotate v + r.position

/-- Apply the local transform first, then its parent. -/
def compose (parent localPose : Rigid3) : Rigid3 :=
  ⟨parent.point localPose.position,parent.rotation.compose localPose.rotation⟩

def inverse (r : Rigid3) : Rigid3 :=
  ⟨-(r.rotation.inverse.rotate r.position),r.rotation.inverse⟩

theorem compose_point (a b : Rigid3) (v : Vector3) :
    (a.compose b).point v = a.point (b.point v) := by
  simp only [compose,point,Rotation3.rotate_add,Rotation3.compose_rotate,Vector3.add_assoc]

theorem inverse_point (r : Rigid3) (v : Vector3) :
    r.inverse.point (r.point v) = v := by
  simp only [inverse,point,Rotation3.rotate_add,Rotation3.inverse_rotate,Vector3.add_cancel]

theorem point_inverse (r : Rigid3) (v : Vector3) :
    r.point (r.inverse.point v) = v := by
  have eq : r.inverse.point v = r.rotation.inverse.rotate (v-r.position) := by
    rw [Rotation3.rotate_sub]
    simp only [point,inverse,Vector3.add_eq,Vector3.sub_eq,Vector3.neg_eq,Vector3.mk.injEq]
    grind
  rw [eq,point,Rotation3.rotate_inverse]
  cases v
  simp only [Vector3.sub_eq,Vector3.add_eq,Vector3.mk.injEq]
  grind

theorem distance (r : Rigid3) (a b : Vector3) :
    (r.point a - r.point b).normSq = (a - b).normSq := by
  rw [point,point,Vector3.offset,← Rotation3.rotate_sub,Rotation3.rotate_norm]

/-- Match the entire child pivot frame to a parent socket, including orientation. -/
def attach (parent socket pivot : Rigid3) := (parent.compose socket).compose pivot.inverse

theorem attach_point (parent socket pivot : Rigid3) (v : Vector3) :
    (parent.attach socket pivot).point (pivot.point v) = parent.point (socket.point v) := by
  rw [attach,compose_point,inverse_point,compose_point]

/-- Recover the local transform that preserves a world pose under a new parent. -/
def relativeTo (world parent : Rigid3) := parent.inverse.compose world

theorem relativeTo_point (world parent : Rigid3) (v : Vector3) :
    (parent.compose (world.relativeTo parent)).point v = world.point v := by
  rw [relativeTo,compose_point,compose_point,point_inverse]

end Rigid3

def Attachment3.rigid (a : Attachment3) : Rigid3 :=
  {position := a.socket.toVector - a.localPivot.toVector}

theorem Attachment3.rigid_world (a : Attachment3) (p : Vec3) :
    a.rigid.point p.toVector = (a.world p).toVector := by
  simp only [rigid,Rigid3.point,Rotation3.identity_rotate,world,Vec3.toVector,Vec3.add_x,
    Vec3.add_y,Vec3.add_z,Vector3.add_eq,Vector3.sub_eq,Vector3.mk.injEq]
  rw [show (p-a.localPivot).x = p.x-a.localPivot.x from rfl,
    show (p-a.localPivot).y = p.y-a.localPivot.y from rfl,
    show (p-a.localPivot).z = p.z-a.localPivot.z from rfl]
  simp only [Rat.intCast_add,Rat.intCast_sub]
  grind

end Gamelib
