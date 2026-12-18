import Gamelib.Physics.BodyConstraints

/-! Rational interval arithmetic for a moving point on a quaternion arc. -/

namespace Gamelib.Motion.RotationSearch.Internal

structure Range where
  lo : Rat
  hi : Rat
  deriving Repr

namespace Range

def has (r : Range) (x : Rat) := r.lo ≤ x ∧ x ≤ r.hi

def exactValue (x : Rat) : Range := ⟨x,x⟩
instance : Add Range := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Neg Range := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
instance : Sub Range := ⟨fun a b => a + -b⟩

private def low (x : Rat) (r : Range) :=
  if 0 ≤ x then x*r.lo else x*r.hi

private def high (x : Rat) (r : Range) :=
  if 0 ≤ x then x*r.hi else x*r.lo

instance : Mul Range := ⟨fun a b =>
  ⟨min (low a.lo b) (low a.hi b),max (high a.lo b) (high a.hi b)⟩⟩

variable {a b : Range} {x y : Rat}

theorem point (x : Rat) : (exactValue x).has x := ⟨Rat.le_refl,Rat.le_refl⟩
theorem add (ha : a.has x) (hb : b.has y) : (a+b).has (x+y) := by
  change a.lo + b.lo ≤ x+y ∧ x+y ≤ a.hi + b.hi
  unfold has at *
  grind
theorem neg (ha : a.has x) : (-a).has (-x) := by
  change -a.hi ≤ -x ∧ -x ≤ -a.lo
  unfold has at ha
  grind
theorem sub (ha : a.has x) (hb : b.has y) : (a-b).has (x-y) := by
  rw [Rat.sub_eq_add_neg]
  exact add ha (neg hb)

private theorem times (c : Rat) (hb : b.has y) : low c b ≤ c*y ∧ c*y ≤ high c b := by
  unfold low high
  split
  · rename_i pos
    exact ⟨Rat.mul_le_mul_of_nonneg_left hb.1 pos,Rat.mul_le_mul_of_nonneg_left hb.2 pos⟩
  · have pos : 0 ≤ -c := by grind
    have := Rat.mul_le_mul_of_nonneg_left hb.1 pos
    have := Rat.mul_le_mul_of_nonneg_left hb.2 pos
    grind

theorem mul (ha : a.has x) (hb : b.has y) : (a*b).has (x*y) := by
  change min (low a.lo b) (low a.hi b) ≤ x*y ∧ x*y ≤ max (high a.lo b) (high a.hi b)
  have i := times a.lo hb
  have j := times a.hi hb
  have k := times y ha
  simp only [Rat.min_def,Rat.max_def]
  unfold low high at k
  grind

def reciprocal? (r : Range) : Option Range :=
  if 0 < r.lo then some ⟨r.hi⁻¹,r.lo⁻¹⟩ else none

private theorem inv_le {a b : Rat} (pos : 0 < a) (le : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have pb : 0 < b := by grind
  have := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt (Rat.inv_pos.mpr pb))
  rw [Rat.mul_inv_cancel b (Rat.ne_of_gt pb)] at this
  have h := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rw [← Rat.mul_assoc,Rat.inv_mul_cancel a (Rat.ne_of_gt pos),Rat.one_mul,Rat.mul_one] at h
  exact h

theorem reciprocal (ha : a.has x) (ok : a.reciprocal? = some b) : b.has x⁻¹ := by
  unfold reciprocal? at ok
  split at ok
  · rename_i pos
    cases ok
    exact ⟨inv_le (by have := ha.1; grind) ha.2,inv_le pos ha.1⟩
  contradiction

end Range

open Range (exactValue)

structure Triple where
  x : Range
  y : Range
  z : Range

def Triple.has (v : Triple) (p : Vector3) := v.x.has p.x ∧ v.y.has p.y ∧ v.z.has p.z

private structure Quad where
  w : Range
  x : Range
  y : Range
  z : Range

private def Quad.has (q : Quad) (p : Quaternion) :=
  q.w.has p.w ∧ q.x.has p.x ∧ q.y.has p.y ∧ q.z.has p.z

private def Quad.mul (a b : Quad) : Quad :=
  ⟨a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
   a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
   a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x,
   a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w⟩

private theorem Quad.mul_has {a b : Quad} {x y : Quaternion}
    (ha : a.has x) (hb : b.has y) : (a.mul b).has (x.mul y) := by
  obtain ⟨aw,ax,ay,az⟩ := ha
  obtain ⟨bw,bx,by',bz⟩ := hb
  exact ⟨Range.sub (Range.sub (Range.sub (Range.mul aw bw) (Range.mul ax bx)) (Range.mul ay by'))
      (Range.mul az bz),
    Range.sub (Range.add (Range.add (Range.mul aw bx) (Range.mul ax bw)) (Range.mul ay bz))
      (Range.mul az by'),
    Range.add (Range.add (Range.sub (Range.mul aw by') (Range.mul ax bz)) (Range.mul ay bw))
      (Range.mul az bx),
    Range.add (Range.sub (Range.add (Range.mul aw bz) (Range.mul ax by')) (Range.mul ay bx))
      (Range.mul az bw)⟩

private def Quad.rotate? (q : Quad) (v : Vector3) : Option Triple := do
  let inv ← (q.w*q.w + q.x*q.x + q.y*q.y + q.z*q.z).reciprocal?
  let p := q.mul ⟨exactValue 0,exactValue v.x,exactValue v.y,exactValue v.z⟩
  let r := p.mul ⟨q.w,-q.x,-q.y,-q.z⟩
  return ⟨inv*r.x,inv*r.y,inv*r.z⟩

private theorem Quad.rotate_has {q : Quad} {r : Rotation3} (v : Vector3) {out : Triple}
    (h : q.has r.q) (ok : q.rotate? v = some out) : out.has (r.rotate v) := by
  simp only [rotate?,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
    Option.some.injEq] at ok
  obtain ⟨inv,good,rfl⟩ := ok
  obtain ⟨hw,hx,hy,hz⟩ := h
  have scale := Range.reciprocal (Range.add (Range.add (Range.add (Range.mul hw hw)
    (Range.mul hx hx)) (Range.mul hy hy)) (Range.mul hz hz)) good
  have a : (Quad.mk (exactValue 0) (exactValue v.x) (exactValue v.y) (exactValue v.z)).has
      (Quaternion.pure v) := ⟨Range.point _,Range.point _,Range.point _,Range.point _⟩
  have b : (Quad.mk q.w (-q.x) (-q.y) (-q.z)).has r.q.conj :=
    ⟨hw,Range.neg hx,Range.neg hy,Range.neg hz⟩
  obtain ⟨_,x,y,z⟩ := Quad.mul_has (Quad.mul_has ⟨hw,hx,hy,hz⟩ a) b
  exact ⟨Range.mul scale x,Range.mul scale y,Range.mul scale z⟩

-- Match the sign convention of Rotation3.mix on the open interval. The
-- definitional equality in chord_has checks this choice against its implementation.
private def canonical (a : Rotation3) : Rotation3 :=
  let q := a.q
  let first := if q.w ≠ 0 then q.w else if q.x ≠ 0 then q.x else if q.y ≠ 0 then q.y else q.z
  if first < 0 then a.opposite else a

private def blend (s : Range) (a b : Rat) :=
  exactValue a + s * exactValue (b-a)

private theorem blend_has {s : Range} {t : Rat} (h : s.has t) (a b : Rat) :
    (blend s a b).has ((1-t)*a+t*b) := by
  rw [show (1-t)*a+t*b = a + t*(b-a) by grind]
  exact Range.add (Range.point _) (Range.mul h (Range.point _))

private def chord (a b : Rotation3) (s : Range) : Quad :=
  let p := (canonical a).q
  let c := canonical b
  let q := (if p.dot c.q < 0 then c.opposite else c).q
  ⟨blend s p.w q.w,blend s p.x q.x,blend s p.y q.y,blend s p.z q.z⟩

private theorem chord_has (a b : Rotation3) {s : Range} {t : Rat}
    (h : s.has t) (lo : 0 < t) (hi : t < 1) :
    (chord a b s).has (a.mix b t).q := by
  rw [Rotation3.mix,dite_eq_left lo,dite_eq_left hi]
  exact ⟨blend_has h _ _,blend_has h _ _,blend_has h _ _,blend_has h _ _⟩

private def sweep? (g : RigidSweep) (v : Vector3) (s : Range) : Option Triple := do
  let r ← (chord g.start.rotation g.stop.rotation s).rotate? v
  let a := g.start.position
  let b := g.stop.position
  return ⟨r.x + blend s a.x b.x,r.y + blend s a.y b.y,r.z + blend s a.z b.z⟩

private theorem sweep_has (g : RigidSweep) (v : Vector3) {s : Range} {t : Rat} {out : Triple}
    (h : s.has t) (lo : 0 < t) (hi : t < 1) (ok : sweep? g v s = some out) :
    out.has ((g.atTime t).point v) := by
  simp only [sweep?,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨r,good,rfl⟩ := ok
  obtain ⟨x,y,z⟩ := Quad.rotate_has v (chord_has _ _ h lo hi) good
  rw [RigidSweep.atTime,ite_eq_right (Rat.not_le.mpr lo),ite_eq_right (Rat.not_le.mpr hi)]
  exact ⟨Range.add x (blend_has h _ _),Range.add y (blend_has h _ _),Range.add z (blend_has h _ _)⟩

variable {I J : Type} (left right : RigidSweep) (a : Sphere I) (b : Sphere J)

/-- A sufficient separation test on any part of the open frame. A range
including a zero quaternion denominator cannot certify separation. -/
def apart (s : Range) : Bool :=
  match sweep? left a.center s, sweep? right b.center s with
  | some p,some q =>
    let x := p.x - q.x
    let y := p.y - q.y
    let z := p.z - q.z
    (a.radius+b.radius)*(a.radius+b.radius) < (x*x + y*y + z*z).lo
  | _,_ => false

theorem apart_sound {s : Range} {t : Rat} (h : s.has t) (lo : 0 < t) (hi : t < 1)
    (ok : apart left right a b s) : a.touches b (left.atTime t) (right.atTime t) = false := by
  unfold apart at ok
  split at ok
  · rename_i p q lp rq
    obtain ⟨ax,ay,az⟩ := sweep_has left a.center h lo hi lp
    obtain ⟨bx,by',bz⟩ := sweep_has right b.center h lo hi rq
    have x := Range.sub ax bx
    have y := Range.sub ay by'
    have z := Range.sub az bz
    have lower := (Range.add (Range.add (Range.mul x x) (Range.mul y y)) (Range.mul z z)).1
    exact decide_eq_false (fun le => (Rat.not_le.mpr (of_decide_eq_true ok)) (Rat.le_trans lower le))
  contradiction

end Gamelib.Motion.RotationSearch.Internal
