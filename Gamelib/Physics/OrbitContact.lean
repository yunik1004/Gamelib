import Gamelib.Physics.ContactTime
import Gamelib.Space.Rigid

/-! Earliest contact of a sphere orbiting a fixed axis with a stationary sphere. -/

namespace Gamelib.Motion

/-- In the orbit frame, the moving center starts at (arm,0,0) and rotates
about Z. The tangent of half the angle is slope times time raised to
power+1. Use the sum of the sphere radii for distance. -/
structure OrbitContact where
  arm : Rat
  target : Vector3
  distance : Rat
  nonneg : 0 ≤ distance := by decide +kernel
  slope : Rat := 1
  power : Nat := 0

namespace OrbitContact
variable (o : OrbitContact)

/-- Multiply the squared gap by the positive half-angle denominator
and use time^(power+1) as the independent variable. -/
def gap : Quadratic :=
  let c := o.arm^2 + o.target.normSq - o.distance^2
  ⟨(c + 2*o.arm*o.target.x)*o.slope^2,
    -4*o.arm*o.target.y*o.slope,c - 2*o.arm*o.target.x⟩

/-- Test the entire prefix, including tangencies between rational samples. -/
def clearThrough (t : Rat) : Bool :=
  (o.gap.contactWindow (t^(o.power+1)) 0).isNone

def refine (lo hi : Rat) : Nat → Rat × Rat
  | 0 => (lo,hi)
  | n+1 =>
    let m := (lo+hi)/2
    if o.clearThrough m then refine m hi n else refine lo m n

/-- Bracket the earliest contact over the unit frame. The upper endpoint
can lie after separation. Initial overlap gives a singleton. -/
def first? (bits : Nat) : Option (Rat × Rat) :=
  if o.clearThrough 1 then none
  else if o.clearThrough 0 then some (o.refine 0 1 bits)
  else some (0,0)

private theorem width (bits : Nat) (lo hi : Rat) :
    let p := o.refine lo hi bits
    (p.2 - p.1) * 2^bits = hi - lo := by
  induction bits generalizing lo hi with
  | zero => simp [refine]
  | succ n ih =>
    simp only [refine,Rat.pow_succ,← Rat.mul_assoc]
    split
    · rw [ih]; grind
    · rw [ih]; grind

theorem first?_width {bits : Nat} {p : Rat × Rat} (ok : o.first? bits = some p) :
    (p.2 - p.1) * 2^bits ≤ 1 := by
  unfold first? at ok
  split at ok
  · contradiction
  split at ok <;> cases ok
  · have := o.width bits 0 1; dsimp at this; grind
  · dsimp; grind

end OrbitContact
end Gamelib.Motion
