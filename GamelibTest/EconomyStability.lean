import Gamelib.Simulation.EconomyStability

namespace GamelibTest.EconomyStability
open Gamelib

private def town : EconomyStability :=
  {keepA := 1/2, toB := 1/4, keepB := 1/4, toA := 1/2, mintA := 2, mintB := 1}

#guard town.stable 12
#guard !town.stable 11
#guard !town.stable (-1)
#guard town.step (12,0) == (8,4)
#guard town.step (0,12) == (8,4)
#guard town.advance (8,4) 10 == (8,4)
#guard town.advance (7,1) 0 == (7,1)
#guard !({town with toA := 3/4, valid := by decide +kernel}).stable 12
#guard !({town with toB := 1, valid := by decide +kernel}).stable 12
#guard ({town with mintA := 0, mintB := 0, valid := by decide +kernel}).stable 0

example (n : Nat) : EconomyStability.Within 12 (town.advance (1,4) n) :=
  town.advance_within (by decide +kernel) (by unfold EconomyStability.Within; decide +kernel) n

end GamelibTest.EconomyStability
