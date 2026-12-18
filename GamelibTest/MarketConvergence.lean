import Gamelib.Simulation.MarketConvergence

namespace GamelibTest.MarketConvergence
open Gamelib

inductive Key | price | balance deriving DecidableEq
open Key

private def market : LinearMarket Key where
  keys := [price,balance]
  intercept _ := 10
  weight
    | price, balance => -1/4
    | _, _ => 1/4

private def target : Key → Rat
  | price => 8
  | balance => 16

private def initial : Key → Rat := fun _ => 0

#guard market.contracts target (1/2)
#guard !market.contracts target (1/3)
#guard !market.contracts target 1
#guard !market.contracts initial (1/2)
#guard !({market with weight := fun _ _ => 1} : LinearMarket Key).contracts target (1/2)
#guard market.close initial target 16
#guard !market.close initial target 15
#guard market.step initial price == 10
#guard market.advance initial 2 balance == 15
#guard market.close (market.advance initial 10) target (1/64)
#guard LinearMarket.horizon 16 (1/2) (1/8) == 256

example (n : Nat) (h : 256 ≤ n) :
    market.close (market.advance initial n) target (1/8) :=
  market.converge (r := 16) (q := 1/2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.le_trans (by decide +kernel) h)

end GamelibTest.MarketConvergence
