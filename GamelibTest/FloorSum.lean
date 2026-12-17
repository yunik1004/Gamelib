import Gamelib.Core.FloorSum

namespace GamelibTest.FloorSum
open Gamelib.Series

#guard (List.range 12).all fun n => (List.range 12).all fun step =>
  (List.range 12).all fun base => (List.range 12).all fun denom =>
    floorSum n step base denom ==
      ((List.range n).map fun i => (step*i+base)/denom).sum

private def big := 10^50
#guard floorSum (3*big) 2 3 3 == 3*big*big+big
#guard floorSum big 0 23 7 == 3*big
#guard floorSum big 23 0 0 == 0
#guard floorSum 0 big big 1 == 0
#guard floorSum big (big-1) 0 big == (big-1)*(big-2)/2

-- Consecutive Fibonacci numbers force a long chain of Euclidean divisions.
-- They are coprime, so the nonzero residues permute 1 through d - 1.
#guard Id.run do
  let mut s := 1
  let mut d := 2
  for _ in [:4096] do
    let next := s + d
    s := d
    d := next
  return floorSum d s 0 d == (s-1)*(d-1)/2

-- Compare the residue test with each term, including empty sequences,
-- constant steps and widths at least as large as the modulus.
private def scanResidues (n step base denom width : Nat) :=
  hasResidue n step base denom width ==
    (List.range n).any (fun i => (step*i + base) % denom < width)

#guard (List.range 7).all fun n => (List.range 8).all fun step =>
  (List.range 8).all fun base => (List.range' 1 7).all fun denom =>
    (List.range 9).all (scanResidues n step base denom)
#guard !hasResidue 3 1 0 0 1

end GamelibTest.FloorSum
