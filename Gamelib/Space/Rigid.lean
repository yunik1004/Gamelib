import Gamelib.Core.LinearLimit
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

private theorem square_nonneg (x : Rat) : 0 ≤ x*x := by
  rcases (show 0 ≤ x ∨ x ≤ 0 from Rat.le_total) with h|h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h' h'; grind

theorem normSq_nonneg (a : Vector3) : 0 ≤ a.normSq :=
  Rat.add_nonneg (Rat.add_nonneg (square_nonneg _) (square_nonneg _)) (square_nonneg _)

/-- The squared length along a segment never exceeds a common endpoint bound. -/
theorem lerp_normSq_le (a b : Vector3) {t bound : Rat} (lo : 0 ≤ t) (hi : t ≤ 1)
    (left : a.normSq ≤ bound) (right : b.normSq ≤ bound) :
    (a.lerp b t).normSq ≤ bound := by
  have eq : (a.lerp b t).normSq =
      (1-t)*a.normSq + t*b.normSq - t*(1-t)*(a-b).normSq := by
    simp only [normSq,lerp,sub_eq]
    grind
  have pos := normSq_nonneg (a-b)
  have rev : 0 ≤ 1-t := by grind
  have := Rat.mul_nonneg (Rat.mul_nonneg lo rev) pos
  have l := Rat.mul_le_mul_of_nonneg_left left rev
  have r := Rat.mul_le_mul_of_nonneg_left right lo
  rw [eq]
  grind

/-- Fraction of the segment from `a` to `b` closest to the origin.
Use relative offsets for the closest approach of two moving points.
A constant offset returns zero. -/
def closestFraction (a b : Vector3) : Rat :=
  let d := (b-a).normSq
  let k := a.x*(a.x-b.x) + a.y*(a.y-b.y) + a.z*(a.z-b.z)
  if k ≤ 0 then 0 else if d ≤ k then 1 else k/d

private theorem quadratic_min (d k : Rat) (hd : 0 ≤ d) :
    let u := if k ≤ 0 then 0 else if d ≤ k then 1 else k/d
    0 ≤ u ∧ u ≤ 1 ∧ ∀ t : Rat, 0 ≤ t → t ≤ 1 →
      d*u*u - 2*k*u ≤ d*t*t - 2*k*t := by
  dsimp only
  split
  · rename_i h
    refine ⟨by decide,by decide,fun t lo _ => ?_⟩
    have := Rat.mul_nonneg (Rat.mul_nonneg hd lo) lo
    have := Rat.mul_nonneg (show 0 ≤ -k by grind) lo
    grind
  split
  · rename_i h
    refine ⟨by decide,by decide,fun t _ hi => ?_⟩
    have h1 : 0 ≤ 1-t := by grind
    have := Rat.mul_nonneg hd (Rat.mul_nonneg h1 h1)
    have := Rat.mul_nonneg (show 0 ≤ k-d by grind) h1
    grind
  have pos : 0 < d := by grind
  have lo : 0 < k/d := by rw [Rat.lt_div_iff pos,Rat.zero_mul]; grind
  have hi : k/d < 1 := by rw [Rat.div_lt_iff pos,Rat.one_mul]; grind
  refine ⟨Rat.le_of_lt lo,Rat.le_of_lt hi,fun t _ _ => ?_⟩
  have eq : k/d*d = k := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have := Rat.mul_nonneg hd (square_nonneg (t-k/d))
  suffices aux : ∀ u : Rat, u*d = k → 0 ≤ d*((t-u)*(t-u)) →
      d*u*u - 2*k*u ≤ d*t*t - 2*k*t from aux _ eq this
  intro u hu hn
  subst k
  grind

theorem closestFraction_spec (a b : Vector3) :
    let u := a.closestFraction b
    0 ≤ u ∧ u ≤ 1 ∧ ∀ t : Rat, 0 ≤ t → t ≤ 1 →
      (a.lerp b u).normSq ≤ (a.lerp b t).normSq := by
  let d := (b-a).normSq
  let k := a.x*(a.x-b.x) + a.y*(a.y-b.y) + a.z*(a.z-b.z)
  have eq (t : Rat) : (a.lerp b t).normSq = a.normSq + (d*t*t - 2*k*t) := by
    simp only [d,k,lerp,normSq,sub_eq]
    grind
  obtain ⟨lo,hi,best⟩ := quadratic_min d k (normSq_nonneg _)
  refine ⟨lo,hi,fun t l h => ?_⟩
  rw [eq,eq]
  exact Rat.add_le_add_left.mpr (best t l h)

/-- A squared distance bound at two fractions holds everywhere between them. -/
theorem lerp_normSq_between (a b : Vector3) {s t u bound : Rat}
    (st : s ≤ t) (tu : t ≤ u) (left : (a.lerp b s).normSq ≤ bound)
    (right : (a.lerp b u).normSq ≤ bound) : (a.lerp b t).normSq ≤ bound := by
  by_cases same : s = u
  · have : t = s := by grind
    exact this.symm ▸ left
  have pos : 0 < u-s := by grind
  let f := (t-s)/(u-s)
  have lo : 0 ≤ f := by
    unfold f
    rw [← Rat.not_lt,Rat.div_lt_iff pos,Rat.zero_mul]
    grind
  have hi : f ≤ 1 := by
    unfold f
    rw [← Rat.not_lt,Rat.lt_div_iff pos,Rat.one_mul]
    grind
  have mix (v : Rat) (eq : v*(u-s) = t-s) :
      (a.lerp b s).lerp (a.lerp b u) v = a.lerp b t := by
    have ht : t = v*(u-s)+s := by grind
    rw [ht]
    simp only [lerp,mk.injEq]
    grind
  rw [← mix f (Rat.div_mul_cancel (Rat.ne_of_gt pos))]
  exact lerp_normSq_le _ _ lo hi left right

/-- Restrict the closest point to the portion of a segment already traversed. -/
theorem closestPrefix_spec (a b : Vector3) {stop : Rat} (lo : 0 ≤ stop) (hi : stop ≤ 1) :
    let u := min (a.closestFraction b) stop
    0 ≤ u ∧ u ≤ stop ∧ ∀ t : Rat, 0 ≤ t → t ≤ stop →
      (a.lerp b u).normSq ≤ (a.lerp b t).normSq := by
  obtain ⟨start,_,best⟩ := a.closestFraction_spec b
  dsimp only
  rw [Rat.min_def]
  split
  · rename_i le
    exact ⟨start,le,fun t l h => best t l (Rat.le_trans h hi)⟩
  · rename_i lt
    refine ⟨lo,Rat.le_refl,fun t l h => ?_⟩
    exact a.lerp_normSq_between b h (by grind) Rat.le_refl (best t l (Rat.le_trans h hi))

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


namespace Box3
variable (box : Box3) (a b : Vector3)

/-- Closed box membership for points with rational coordinates. -/
def ContainsPoint (p : Vector3) : Prop :=
  box.lo.x ≤ p.x ∧ p.x ≤ box.hi.x ∧ box.lo.y ≤ p.y ∧ p.y ≤ box.hi.y ∧
    box.lo.z ≤ p.z ∧ p.z ≤ box.hi.z

private def faces : List (LinearLimit Unit) :=
  [⟨(),a.x-b.x,a.x-box.lo.x⟩,⟨(),b.x-a.x,box.hi.x-a.x⟩,
   ⟨(),a.y-b.y,a.y-box.lo.y⟩,⟨(),b.y-a.y,box.hi.y-a.y⟩,
   ⟨(),a.z-b.z,a.z-box.lo.z⟩,⟨(),b.z-a.z,box.hi.z-a.z⟩]

private theorem faces_iff (t : Rat) :
    (∀ r ∈ box.faces a b, r.Holds t) ↔ box.ContainsPoint (a.lerp b t) := by
  simp [faces,LinearLimit.Holds,ContainsPoint,Vector3.lerp]
  grind

/-- Fractions of the closed segment inside the box. A single touching
point gives equal endpoints. An inverted box has no intersection. -/
def clipSegment : Option (Interval Rat) :=
  (LinearLimit.solve ⟨0,1,by decide⟩ (box.faces a b)).toOption

theorem clipSegment_iff (t : Rat) :
    (∃ span, box.clipSegment a b = some span ∧ span.contains t) ↔
      0 ≤ t ∧ t ≤ 1 ∧ box.ContainsPoint (a.lerp b t) := by
  have spec := LinearLimit.solve_spec ⟨0,1,by decide⟩ (box.faces a b)
  unfold clipSegment
  cases h : LinearLimit.solve ⟨0,1,by decide⟩ (box.faces a b) with
  | ok span =>
    rw [h] at spec
    simpa [Except.toOption,Interval.contains,faces_iff,and_assoc] using spec t
  | error pair =>
    obtain ⟨l,r⟩ := pair
    rw [h] at spec
    obtain ⟨hl,hr,bad⟩ := spec
    refine ⟨by simp [Except.toOption],?_⟩
    rintro ⟨lo,hi,inside⟩
    have all := (box.faces_iff a b t).mpr inside
    exact False.elim (bad t ⟨lo,hi⟩ ⟨all l hl,all r hr⟩)

theorem clipSegment_isSome :
    (box.clipSegment a b).isSome ↔
      ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ box.ContainsPoint (a.lerp b t) := by
  simp only [← clipSegment_iff,Option.isSome_iff_exists]
  exact ⟨fun ⟨s,h⟩ => ⟨s.first,s,h,Rat.le_refl,s.ordered⟩,fun ⟨_,s,h,_⟩ => ⟨s,h⟩⟩

end Box3

end Gamelib
