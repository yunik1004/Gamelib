/-! Exact square-root extraction and rational enclosures for real-valued calculations. -/

namespace Gamelib.Radical

/-- Return the nonnegative square root when it is rational. -/
def sqrtRat? (x : Rat) : Option Rat :=
  let r := (Nat.sqrt x.num.natAbs : Rat) / Nat.sqrt x.den
  if 0 ≤ r ∧ r*r = x then some r else none

theorem sqrtRat?_spec {x r : Rat} (h : sqrtRat? x = some r) : 0 ≤ r ∧ r*r = x := by
  simp [sqrtRat?] at h
  grind

/-- Enclose the principal square root in a closed interval of width at most
one over the requested precision. Reject negative inputs and zero precision.
Rational roots give a singleton even at low precision. -/
def sqrtBounds? (x : Rat) (precision : Nat) : Option (Rat × Rat) := do
  guard (0 ≤ x ∧ 0 < precision)
  if let some r := sqrtRat? x then return (r,r)
  let denom := x.den * precision
  let n := Nat.sqrt (x.num.natAbs * x.den * precision * precision)
  let lo := (n : Rat) / denom
  let hi := ((n+1 : Nat) : Rat) / denom
  guard (0 ≤ lo ∧ lo*lo ≤ x ∧ x ≤ hi*hi ∧ lo ≤ hi ∧ hi-lo ≤ 1 / (precision : Rat))
  return (lo,hi)

theorem sqrtBounds?_spec {x : Rat} {precision : Nat} {b : Rat × Rat}
    (h : sqrtBounds? x precision = some b) :
    0 ≤ b.1 ∧ b.1*b.1 ≤ x ∧ x ≤ b.2*b.2 ∧ b.1 ≤ b.2 ∧ b.2 - b.1 ≤ 1 / (precision : Rat) := by
  unfold sqrtBounds? at h
  cases eq : sqrtRat? x with
  | none =>
    simp [eq,guard,Option.bind_eq_some_iff] at h
    grind
  | some r =>
    have hr := sqrtRat?_spec eq
    simp [eq,guard,Option.bind_eq_some_iff] at h
    have hp : 0 < 1 / (precision : Rat) := by
      rw [Rat.div_def,Rat.one_mul,Rat.inv_pos]
      exact Rat.natCast_pos.mpr (Nat.pos_of_ne_zero h.1.2)
    grind

end Gamelib.Radical
