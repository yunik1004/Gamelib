import Gamelib.Space.Space3

namespace Gamelib

/-- Rational coordinates for directions and offsets after a rotation. -/
structure Vector3 where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, Repr

def Vec3.toVector (v : Vec3) : Vector3 := ⟨v.x,v.y,v.z⟩

def Vector3.normSq (v : Vector3) := v.x*v.x + v.y*v.y + v.z*v.z

/-- Hamilton quaternion in scalar-first order. -/
structure Quaternion where
  w : Rat
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, Repr

namespace Quaternion

def dot (a b : Quaternion) := a.w*b.w + a.x*b.x + a.y*b.y + a.z*b.z

def normSq (q : Quaternion) := q.dot q

def conj (q : Quaternion) : Quaternion := ⟨q.w,-q.x,-q.y,-q.z⟩

def scale (q : Quaternion) (s : Rat) : Quaternion := ⟨s*q.w,s*q.x,s*q.y,s*q.z⟩

def mul (a b : Quaternion) : Quaternion :=
  ⟨a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
   a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
   a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x,
   a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w⟩

theorem normSq_mul (a b : Quaternion) : (a.mul b).normSq = a.normSq * b.normSq := by
  simp only [normSq,dot,mul]
  grind

theorem normSq_conj (a : Quaternion) : a.conj.normSq = a.normSq := by
  simp only [normSq,dot,conj]
  grind

theorem normSq_scale (a : Quaternion) (s : Rat) :
    (a.scale s).normSq = s*s*a.normSq := by
  simp only [normSq,dot,scale]
  grind

def pure (v : Vector3) : Quaternion := ⟨0,v.x,v.y,v.z⟩

def vector (q : Quaternion) : Vector3 := ⟨q.x,q.y,q.z⟩

theorem pure_norm (v : Vector3) : (pure v).normSq = v.normSq := by
  simp [normSq,dot,pure,Vector3.normSq,Rat.zero_add]

theorem sandwich (a : Quaternion) (v : Vector3) : ((a.mul (pure v)).mul a.conj).w = 0 := by
  simp only [mul,pure,conj]
  grind

end Quaternion

/-- A nonzero quaternion. Its magnitude cancels when acting on a vector. -/
structure Rotation3 where
  q : Quaternion
  positive : 0 < q.normSq := by decide +kernel
  deriving Repr, DecidableEq

namespace Rotation3

def identity : Rotation3 := {q := ⟨1,0,0,0⟩}

def ofQuaternion (q : Quaternion) : Option Rotation3 :=
  if h : 0 < q.normSq then some ⟨q,h⟩ else none

/-- Import a key whose components must already have unit length. -/
def ofUnit (q : Quaternion) : Option Rotation3 :=
  if h : q.normSq = 1 then some ⟨q,by rw [h]; decide⟩ else none

theorem ofUnit_iff (q : Quaternion) : (ofUnit q).isSome ↔ q.normSq = 1 := by
  unfold ofUnit
  split <;> simp_all

/-- Apply b first and a second. -/
def compose (a b : Rotation3) : Rotation3 :=
  ⟨a.q.mul b.q,by rw [Quaternion.normSq_mul]; exact Rat.mul_pos a.positive b.positive⟩

def inverse (a : Rotation3) : Rotation3 :=
  ⟨a.q.conj,by rw [Quaternion.normSq_conj]; exact a.positive⟩

def rotate (a : Rotation3) (v : Vector3) :=
  (((a.q.mul (.pure v)).mul a.q.conj).scale a.q.normSq⁻¹).vector

private theorem pure_rotate (a : Rotation3) (v : Vector3) :
    Quaternion.pure (a.rotate v) = ((a.q.mul (.pure v)).mul a.q.conj).scale a.q.normSq⁻¹ := by
  let r := (a.q.mul (.pure v)).mul a.q.conj
  have eq : (r.scale a.q.normSq⁻¹).w = 0 := by
    simp [r,Quaternion.scale,Quaternion.sandwich,Rat.mul_zero]
  change Quaternion.pure (r.scale a.q.normSq⁻¹).vector = r.scale a.q.normSq⁻¹
  unfold Quaternion.pure Quaternion.vector
  rw [← eq]

theorem rotate_norm (a : Rotation3) (v : Vector3) : (a.rotate v).normSq = v.normSq := by
  rw [← Quaternion.pure_norm,pure_rotate,Quaternion.normSq_scale]
  rw [Quaternion.normSq_mul,Quaternion.normSq_mul,Quaternion.normSq_conj,Quaternion.pure_norm]
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt a.positive)
  grind

theorem compose_rotate (a b : Rotation3) (v : Vector3) :
    (a.compose b).rotate v = a.rotate (b.rotate v) := by
  rw [rotate,rotate,pure_rotate]
  simp only [compose,Quaternion.normSq_mul,Rat.inv_mul_rev]
  simp only [Quaternion.vector,Quaternion.scale,Quaternion.mul,Quaternion.conj,
    Quaternion.pure,Vector3.mk.injEq]
  grind

theorem inverse_rotate (a : Rotation3) (v : Vector3) :
    a.inverse.rotate (a.rotate v) = v := by
  rw [← compose_rotate]
  have eq : (a.inverse.compose a).q = ⟨a.q.normSq,0,0,0⟩ := by
    simp only [compose,inverse,Quaternion.conj,Quaternion.mul,Quaternion.normSq,
      Quaternion.dot,Quaternion.mk.injEq]
    grind
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt a.positive)
  cases v
  simp only [rotate,eq,Quaternion.mul,Quaternion.pure,Quaternion.conj,Quaternion.scale,
    Quaternion.vector,Vector3.mk.injEq]
  have sq : (Quaternion.mk a.q.normSq 0 0 0).normSq = a.q.normSq * a.q.normSq := by
    simp only [Quaternion.normSq,Quaternion.dot]
    grind
  rw [sq,Rat.inv_mul_rev]
  grind

/-- The other quaternion representing the same rotation. -/
def opposite (a : Rotation3) : Rotation3 :=
  ⟨a.q.scale (-1),by
    rw [Quaternion.normSq_scale]
    have := a.positive
    grind⟩

theorem opposite_rotate (a : Rotation3) (v : Vector3) :
    a.opposite.rotate v = a.rotate v := by
  simp only [rotate,opposite,Quaternion.normSq_scale]
  rw [show (-1 : Rat)*(-1) = 1 by decide +kernel,Rat.one_mul]
  simp only [Quaternion.vector,Quaternion.mul,Quaternion.scale,Quaternion.conj,Vector3.mk.injEq]
  grind

private def canonical (a : Rotation3) : Rotation3 :=
  let q := a.q
  let first := if q.w ≠ 0 then q.w else if q.x ≠ 0 then q.x else if q.y ≠ 0 then q.y else q.z
  if first < 0 then a.opposite else a

private theorem canonical_opposite (a : Rotation3) : a.opposite.canonical = a.canonical := by
  have pos := a.positive
  simp only [Quaternion.normSq,Quaternion.dot] at pos
  have nz : a.q.w ≠ 0 ∨ a.q.x ≠ 0 ∨ a.q.y ≠ 0 ∨ a.q.z ≠ 0 := by
    apply Classical.byContradiction
    intro h
    have w : a.q.w = 0 := by grind
    have x : a.q.x = 0 := by grind
    have y : a.q.y = 0 := by grind
    have z : a.q.z = 0 := by grind
    rw [w,x,y,z] at pos
    exact (by decide +kernel : ¬(0 : Rat) < 0*0+0*0+0*0+0*0) pos
  have twice : a.opposite.opposite = a := by
    cases a
    simp only [opposite,Quaternion.scale,Rotation3.mk.injEq]
    rename_i q _
    cases q
    simp only [Quaternion.mk.injEq]
    grind
  unfold canonical
  dsimp only
  rw [twice]
  simp only [opposite,Quaternion.scale]
  grind

private def aligned (a b : Rotation3) :=
  if a.q.dot b.q < 0 then b.opposite else b

private theorem aligned_nonneg (a b : Rotation3) : 0 ≤ a.q.dot (a.aligned b).q := by
  unfold aligned
  split
  · simp only [opposite,Quaternion.dot,Quaternion.scale] at *
    grind
  · grind

private def chord (a b : Rotation3) (t : Rat) (lo : 0 < t) (hi : t < 1) : Rotation3 :=
  let p := a.q
  let q := (a.aligned b).q
  let s := 1 - t
  let r : Quaternion := ⟨s*p.w+t*q.w,s*p.x+t*q.x,s*p.y+t*q.y,s*p.z+t*q.z⟩
  have pos : 0 < r.normSq := by
    have eq : r.normSq = s*s*p.normSq + t*t*q.normSq + (s*t+s*t)*p.dot q := by
      simp only [r,Quaternion.normSq,Quaternion.dot]
      grind
    have hs : 0 < s := by unfold s; grind
    have aPos : 0 < s*s*p.normSq := Rat.mul_pos (Rat.mul_pos hs hs) a.positive
    have bPos : 0 < t*t*q.normSq := Rat.mul_pos (Rat.mul_pos lo lo) (a.aligned b).positive
    have st := Rat.mul_pos hs lo
    have cross : 0 ≤ (s*t+s*t)*p.dot q :=
      Rat.mul_nonneg (by grind) (a.aligned_nonneg b)
    rw [eq]
    grind
  ⟨r,pos⟩

/-- Sign-aligned linear interpolation of quaternion representatives. Equal-length
keys give normalized linear interpolation when applied to vectors. -/
def mix (a b : Rotation3) (t : Rat) :=
  if lo : 0 < t then
    if hi : t < 1 then chord a.canonical b.canonical t lo hi else b
  else a

theorem mix_opposite_left (a b : Rotation3) (t : Rat) (v : Vector3) :
    (a.opposite.mix b t).rotate v = (a.mix b t).rotate v := by
  unfold mix
  rw [canonical_opposite]
  split <;> simp [opposite_rotate]

theorem mix_opposite_right (a b : Rotation3) (t : Rat) (v : Vector3) :
    (a.mix b.opposite t).rotate v = (a.mix b t).rotate v := by
  unfold mix
  rw [canonical_opposite]
  split
  · split <;> simp [opposite_rotate]
  · rfl

end Rotation3
end Gamelib
