import Gamelib.Simulation.Strategy

namespace GamelibTest.Strategy
open Gamelib
private def actions := [false,true]
private def coin := Distribution.percent [(true,50),(false,50)]
private def duel : Contest Bool Bool := ⟨actions,actions,fun a b =>
  if a == b then (1,-1) else (-1,1)⟩
#guard duel.pureEquilibria.isEmpty
#guard duel.nash coin coin
#guard duel.interior.any fun (x,y) => x.probability id == 1/2 && y.probability id == 1/2
#guard !duel.nash coin (.certain true)
#guard duel.balanced coin coin 0
#guard !duel.balanced (.certain true) (.certain true) 1
private def asymmetric : Contest Bool Bool := ⟨actions,actions,fun a b =>
  if a != b then (0,0) else if a then (2,3) else (1,1)⟩
#guard asymmetric.pureEquilibria == [(false,false),(true,true)]
#guard asymmetric.interior.any fun (x,y) => x.probability id == 1/4 && y.probability id == 1/3
#guard !({duel with rows := [true]}).nash coin coin
private def hidden : Bayesian Bool Bool Unit Bool Bool :=
  ⟨coin,id,fun _ => (),fun w a b => (if w == a then 1 else 0,if w == b then 1 else 0)⟩
private def plans := hidden.strategic actions actions (fun follow w => follow && w) (fun b _ => b)
#guard plans.payoff true false == (1,1/2)
#guard plans.pureEquilibria == [(true,false),(true,true)]

end GamelibTest.Strategy
