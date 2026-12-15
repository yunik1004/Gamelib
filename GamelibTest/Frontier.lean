import Gamelib.Core.Frontier

namespace GamelibTest.Frontier
open Gamelib

private structure Choice where
  id : Nat
  price : Nat
  usage : Nat
  deriving DecidableEq, Repr

private def keep := Pareto.frontier₂ Choice.price Choice.usage

#guard keep [] == []
#guard keep [⟨1,0,0⟩,⟨2,0,0⟩] == [⟨2,0,0⟩]
#guard keep [⟨0,1,2⟩,⟨1,2,1⟩,⟨2,1,2⟩,⟨3,2,2⟩] == [⟨1,2,1⟩,⟨2,1,2⟩]
#guard keep [⟨0,1,10^100⟩,⟨1,2,0⟩,⟨2,2,10^100⟩] == [⟨0,1,10^100⟩,⟨1,2,0⟩]

-- Each identity can have any of nine (price, usage) pairs.
private def compare (code : Nat) :=
  let rows := (List.range 4).map fun i =>
    let n := code / (9^i) % 9
    Choice.mk i (n/3) (n%3)
  let direct := rows.filter fun x => !rows.any fun y =>
    y.price ≤ x.price && y.usage ≤ x.usage &&
      (y.price < x.price || y.usage < x.usage || y.id > x.id)
  keep rows == direct

#guard (List.range 6561).all compare

private def large := (List.range 8192).map fun i => Choice.mk i (8192-i) i
#guard keep large == large

end GamelibTest.Frontier
