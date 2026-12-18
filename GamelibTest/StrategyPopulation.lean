import Gamelib.Simulation.StrategyPopulation

namespace GamelibTest.StrategyPopulation
open Gamelib

private def players : Population := ⟨10,by decide⟩
private def rotate : MetaDynamics Nat := ⟨fun _ i => .certain ((i+1)%3)⟩
private def even : MetaDynamics Nat := ⟨fun _ _ => ⟨[(0,1),(1,1),(2,1)],by decide⟩⟩
private def start := [(0,3),(1,3),(2,4)]

#guard players.counts (⟨[(0,1),(1,2),(0,1),(2,2)],by decide⟩) == start
#guard players.updateCounts rotate [] matches .error 0
#guard players.updateCounts rotate [(0,11)] matches .error 11
#guard !players.equilibrium rotate []
#guard !players.equilibrium rotate start
#guard players.equilibrium even start
#guard ((players.forecastCounts rotate start 2).get? 3).isNone
#guard ((players.forecastCounts rotate start 3).get? (10^30)).any fun x =>
  x.toOption == some [(1,3),(2,3),(0,4)]
#guard ((players.forecastCounts even start 1).get? (10^30)).any fun x => x.toOption == some start
#guard (players.forecastCounts rotate [] 1).get? (10^30) matches some (.error 0)

-- Compaction drops a zero-weight row even when every player keeps their strategy.
private def keep : MetaDynamics Bool := ⟨fun _ a => .certain a⟩
#guard !players.equilibrium keep [(true,0),(false,10)]
#guard players.equilibrium keep [(false,10)]

private def thirds : Distribution Nat := ⟨[(0,1),(1,1),(2,1)],by decide⟩
#guard (Population.mk 1 (by decide)).counts thirds == [(0,0),(1,0),(2,1)]
#guard (Population.mk (3*10^50) (by decide)).counts thirds == [(0,10^50),(1,10^50),(2,10^50)]
#guard (players.counts (players.mix 7)).head? == some (true,7)

end GamelibTest.StrategyPopulation
