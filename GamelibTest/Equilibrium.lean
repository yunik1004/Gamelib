import Gamelib.Simulation.Equilibrium

namespace GamelibTest.Equilibrium
open Gamelib

private def cycle : Contest Nat Nat := ⟨[0,1,2],[0,1,2],fun a b =>
  if a == b then (0,0) else if (a+1)%3 == b then (1,-1) else (-1,1)⟩
#guard cycle.interior.isNone && cycle.pureEquilibria.isEmpty
#guard cycle.equilibria.length == 1
#guard cycle.equilibria.all fun (x,y) =>
  cycle.balancedNash x y 0 && [0,1,2].all fun i =>
    x.probability (· == i) == 1/3 && y.probability (· == i) == 1/3
#guard !cycle.balancedNash (.certain 5) (.certain 5) 0
#guard !cycle.balancedNash (.certain 0) (.certain 0) 0
#guard ({cycle with rows := []}).equilibria.isEmpty
#guard ({cycle with rows := [0,0,1,2]}).equilibria.length == 1

-- Column two gives a constant payoff. It ties both other columns only at a fair mixture.
private def outside : Contest Bool Nat := ⟨[false,true],[0,1,2],fun a b =>
  if b == 2 then (0,1) else if a == (b == 1) then (-2,2) else (0,0)⟩
#guard outside.equilibria.any fun (x,y) =>
  x.probability id == 1/2 && y.probability (· == 2) == 1
#guard outside.equilibria.any fun (x,y) =>
  x.probability id == 1/2 && y.probability (· == 1) == 1/2

private def tied : Contest Nat Nat := ⟨[0,1],[0,1,2],fun _ _ => (1,1)⟩
#guard tied.equilibria.length == 6

-- Every binary-payoff 2 by 3 game has a witness. Check unilateral deviations
-- directly against expected values, independently of the support search.
private def verify (mask : Nat) : Bool :=
  let g : Contest Nat Nat := ⟨[0,1],[0,1,2],fun i j =>
    (if mask.testBit (3*i+j) then 1 else 0,if mask.testBit (6+3*i+j) then 1 else 0)⟩
  let pairs := g.equilibria
  !pairs.isEmpty && pairs.all fun (x,y) =>
    let (a,b) := g.expected x y
    g.rows.all (fun i => (g.expected (.certain i) y).1 ≤ a) &&
    g.columns.all (fun j => (g.expected x (.certain j)).2 ≤ b)
#guard (List.range 4096).all verify

end GamelibTest.Equilibrium
