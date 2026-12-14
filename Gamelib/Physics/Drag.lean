import Gamelib.Time.Spacetime

namespace Gamelib.Motion

/-- Enclose exp(-x) by reciprocating a positive Taylor sum and a geometric tail bound.
Split x into equal pieces of size at most one before raising the bounds to a power. -/
def dragBounds (x : Rat) (order : Nat) : Option (Rat × Rat) := Id.run do
  if x < 0 then return none
  let pieces := max 1 x.ceil.toNat
  let y := x / pieces
  let mut term : Rat := 1
  let mut total : Rat := 1
  for i in [:order] do
    term := term * y / (i+1 : Nat)
    total := total + term
  let tail := (term * y / (order+1 : Nat)) / (1 - y / (order+2 : Nat))
  return some ((1/(total+tail))^pieces,(1/total)^pieces)

/-- The tolerance applies to the multiplier. Reject an insufficient series order. -/
def damp (velocity rate elapsed tolerance : Rat) (order : Nat := 8) : Option Rat := do
  guard (rate ≥ 0 && elapsed ≥ 0 && tolerance ≥ 0)
  if rate == 0 || elapsed == 0 then return velocity
  let (lo,hi) ← dragBounds (rate * elapsed) order
  guard (hi - lo ≤ 2 * tolerance)
  return velocity * ((lo+hi)/2)

theorem damp_zero (v r tol : Rat) (n : Nat) (hr : r ≥ 0) (ht : tol ≥ 0) :
    damp v r 0 tol n = some v := by
  simp [damp,hr,ht,guard]

end Gamelib.Motion
