import Gamelib.Simulation.StrategyConvergence

namespace GamelibTest.StrategyConvergence
open Gamelib

private def p : Population := ⟨10, by decide⟩
private def reset : MetaDynamics Nat := ⟨fun _ _ => .certain 1⟩
private def rotate : MetaDynamics Nat := ⟨fun _ i => .certain ((i+1)%3)⟩
#guard Population.allocations [0] (10^15) == [[(0,10^15)]]
#guard (Population.allocations [0,1] 10000).length == 10001
#guard (Population.allocations [0,1,2] 10).length == 66
#guard !p.allSettleBy reset [] 4
#guard !p.allSettleBy reset [0,1,2] 0
#guard p.allSettleBy reset [0,1,2] 1
#guard !p.allSettleBy rotate [0,1,2] (10^10)
#guard !p.settledBy reset [(1,11)] 2
#guard p.settledBy reset [(1,10)] 0

end GamelibTest.StrategyConvergence
