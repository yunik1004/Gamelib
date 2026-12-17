import Gamelib.Core.Radical
import Gamelib.Space.Rigid

/-! Keep unit directions and angle thresholds exact when a length is irrational. -/

namespace Gamelib

/-- The exact signed value `numerator / √radicand`. Structural equality compares
the two fields. Equivalent ratios can use different representations. -/
structure RootRatio where
  numerator : Rat
  radicand : Rat
  positive : 0 < radicand := by decide +kernel
  deriving Repr, DecidableEq

namespace RootRatio

def square (x : RootRatio) : Rat := x.numerator * x.numerator / x.radicand

/-- Compare with a signed threshold without evaluating a square root.
For two negative values, a smaller square means a larger value. -/
def atLeast (x : RootRatio) (threshold : Rat) : Bool :=
  if 0 ≤ x.numerator then threshold ≤ 0 || threshold * threshold ≤ x.square
  else threshold < 0 && x.square ≤ threshold * threshold

private theorem le_square {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ b ↔ a*a ≤ b*b := by
  constructor
  · intro le
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right le ha)
      (Rat.mul_le_mul_of_nonneg_left le hb)
  · intro le
    by_cases h : b < a
    · have := Rat.mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind)
      grind
    · grind

/-- Any rational value with the same sign and square agrees with the comparison. -/
theorem atLeast_iff (x : RootRatio) (threshold value : Rat)
    (sign : 0 ≤ x.numerator ↔ 0 ≤ value) (sq : value*value = x.square) :
    x.atLeast threshold ↔ threshold ≤ value := by
  simp only [atLeast,sign,← sq]
  split
  · rename_i pos
    by_cases low : threshold ≤ 0
    · simp [low]; grind
    · simp [low,← le_square (show 0 ≤ threshold by grind) pos]
  · by_cases low : threshold < 0
    · have eq := le_square (show 0 ≤ -value by grind) (show 0 ≤ -threshold by grind)
      simp [low]
      grind
    · simp [low]; grind

/-- Recover a rational value when the squared magnitude has a rational root.
This also handles zero over an irrational length. -/
def toRat? (x : RootRatio) : Option Rat :=
  (Radical.sqrtRat? x.square).map fun r => if 0 ≤ x.numerator then r else -r

theorem toRat?_spec {x : RootRatio} {v : Rat} (h : x.toRat? = some v) :
    (0 ≤ x.numerator ↔ 0 ≤ v) ∧ v*v = x.square := by
  obtain ⟨r,hit,rfl⟩ := Option.map_eq_some_iff.mp h
  have hr := Radical.sqrtRat?_spec hit
  split
  · grind
  · have pos : 0 < -x.numerator := by grind
    have hs : 0 < x.square := by
      rw [square,Rat.div_def]
      apply Rat.mul_pos _ (Rat.inv_pos.mpr x.positive)
      have := Rat.mul_pos pos pos
      grind
    grind

/-- Enclose the signed value in a closed interval. Use a positive precision
to request a width of at most its reciprocal. -/
def bounds? (x : RootRatio) (precision : Nat) : Option (Rat × Rat) :=
  (Radical.sqrtBounds? x.square precision).map fun (lo,hi) =>
    if 0 ≤ x.numerator then (lo,hi) else (-hi,-lo)

theorem bounds?_spec {x : RootRatio} {precision : Nat} {b : Rat × Rat}
    (ok : x.bounds? precision = some b) :
    b.1 ≤ b.2 ∧ b.2 - b.1 ≤ 1 / (precision : Rat) ∧
      (if 0 ≤ x.numerator then
        0 ≤ b.1 ∧ b.1*b.1 ≤ x.square ∧ x.square ≤ b.2*b.2
       else b.2 ≤ 0 ∧ b.2*b.2 ≤ x.square ∧ x.square ≤ b.1*b.1) := by
  obtain ⟨⟨lo,hi⟩,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  have spec := Radical.sqrtBounds?_spec h
  simp only at spec ⊢
  split <;> simp only <;> grind

end RootRatio

/-- Normalize a nonzero axis symbolically by dividing by the square root of
its squared length. Equality compares the original axes, including their scale. -/
structure UnitDirection where
  axis : Vector3
  positive : 0 < axis.normSq := by decide +kernel
  deriving Repr, DecidableEq

namespace UnitDirection

def ofVector (axis : Vector3) : Option UnitDirection :=
  if h : 0 < axis.normSq then some ⟨axis,h⟩ else none

theorem ofVector_iff (v : Vector3) : (ofVector v).isSome ↔ 0 < v.normSq := by
  unfold ofVector
  split <;> simp_all

/-- Exact X, Y and Z components with a shared radical denominator. -/
def components (d : UnitDirection) : RootRatio × RootRatio × RootRatio :=
  (⟨d.axis.x,d.axis.normSq,d.positive⟩,⟨d.axis.y,d.axis.normSq,d.positive⟩,
    ⟨d.axis.z,d.axis.normSq,d.positive⟩)

theorem components_norm (d : UnitDirection) :
    d.components.1.square + d.components.2.1.square + d.components.2.2.square = 1 := by
  let v := d.axis
  have eq := Rat.mul_inv_cancel v.normSq (Rat.ne_of_gt d.positive)
  simp only [components,RootRatio.square,Rat.div_def]
  unfold v at eq
  rw [← eq]
  simp only [Vector3.normSq]
  grind

/-- The cosine of the angle between two directions. Use `RootRatio.atLeast`
to test the inclusive edge of a viewing cone, including cones wider than 180°. -/
def cosine (a b : UnitDirection) : RootRatio :=
  ⟨a.axis.x*b.axis.x + a.axis.y*b.axis.y + a.axis.z*b.axis.z,
   a.axis.normSq*b.axis.normSq,Rat.mul_pos a.positive b.positive⟩

theorem cosine_bounds (a b : UnitDirection) :
    0 ≤ (a.cosine b).square ∧ (a.cosine b).square ≤ 1 := by
  let u := a.axis
  let v := b.axis
  have cross := Vector3.normSq_nonneg
    ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
  have pos := (a.cosine b).positive
  rw [RootRatio.square]
  constructor
  · rw [← Rat.not_lt,Rat.div_lt_iff pos,Rat.zero_mul,Rat.not_lt]
    let t := (a.cosine b).numerator
    by_cases h : 0 ≤ t
    · exact Rat.mul_nonneg h h
    have h' : 0 ≤ -t := by grind
    have := Rat.mul_nonneg h' h'
    change 0 ≤ t*t
    grind
  · rw [← Rat.not_lt,Rat.lt_div_iff pos,Rat.one_mul,Rat.not_lt]
    simp only [u,v,cosine,Vector3.normSq] at cross ⊢
    grind

def rotate (d : UnitDirection) (r : Rotation3) : UnitDirection :=
  ⟨r.rotate d.axis,by rw [r.rotate_norm]; exact d.positive⟩

theorem cosine_rotate (a b : UnitDirection) (r : Rotation3) :
    (a.rotate r).cosine (b.rotate r) = a.cosine b := by
  have ha := r.rotate_norm a.axis
  have hb := r.rotate_norm b.axis
  have hab := r.rotate_norm (a.axis - b.axis)
  rw [r.rotate_sub] at hab
  simp only [cosine,rotate,RootRatio.mk.injEq,ha,hb,and_true]
  simp only [Vector3.normSq,Vector3.sub_eq] at ha hb hab
  grind

end UnitDirection
end Gamelib
