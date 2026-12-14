import Gamelib.Core.Charge

namespace GamelibTest.Charge
open Gamelib

private def rate := (Gamelib.Charge.fixed 5).add (.tiered [(2,3),(0,99),(3,1)] 4)

#guard (List.range 8).map rate.cost == [0,8,11,12,13,14,18,22]
#guard (List.range 8).map (Gamelib.Charge.blocks 3 5).cost == [0,5,5,5,10,10,10,15]
#guard (Gamelib.Charge.tiered [] 3).cost (10^40) == 3 * 10^40
#guard (Gamelib.Charge.blocks 1 7).cost 13 == 91

-- Compare tier totals with an explicit price for each individual unit.
private def verify (first second : Nat) :=
  let tiers := Gamelib.Charge.tiered [(first,3),(second,1)] 4
  (List.range 20).all fun n =>
    let units := (List.range n).map fun i =>
      if i < first then 3 else if i < first + second then 1 else 4
    tiers.cost n == units.sum

#guard (List.range 10).all fun a => (List.range 10).all (verify a)

end GamelibTest.Charge
