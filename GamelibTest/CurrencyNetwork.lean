import Gamelib.Simulation.CurrencyNetwork
import Gamelib.Simulation.EconomyStability

namespace GamelibTest.CurrencyNetwork
open Gamelib

private def cycle : CurrencyNetwork Nat where
  keys := [0,1,2]
  mint k := if k == 0 then 1 else 0
  rate i j := if i == j then 1/2 else if j == (i+1)%3 then 1/4 else 0

#guard cycle.maxOutput == 3/4
#guard cycle.stable 4
#guard !cycle.stable (4-1/1000)
#guard !cycle.stable (-1)
#guard !({cycle with rate := fun _ _ => -1}).stable 100
#guard !({cycle with mint := fun _ => -1}).stable 100
#guard !({cycle with rate := fun _ _ => 1}).stable 100
#guard ({cycle with mint := fun _ => 0}).stable 0
#guard cycle.keys.map (cycle.advance (fun i => if i == 2 then 4 else 0) 1) == [2,0,2]
#guard cycle.total (cycle.advance (fun i => if i == 2 then 4 else 0) 100) == 4

private def pair : EconomyStability :=
  {keepA := 1/2, toB := 1/4, keepB := 1/4, toA := 1/2, mintA := 2, mintB := 1}
private def network : CurrencyNetwork Bool where
  keys := [true,false]
  mint a := if a then 2 else 1
  rate _ a := if a then 1/2 else 1/4

#guard (List.range 20).all fun n => network.stable n == pair.stable n
#guard (List.range 20).all fun n =>
  let s := network.advance (fun i => if i then 3 else 4) n
  (s true,s false) == pair.advance (3,4) n

end GamelibTest.CurrencyNetwork
