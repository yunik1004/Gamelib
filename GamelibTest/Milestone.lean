import Gamelib.Simulation.Milestone
import Gamelib.Simulation.StandingIndex.Basic

namespace GamelibTest.Milestone
open Gamelib

private def game : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s n => if n > 4 then none else some ⟨n,[s,n]⟩⟩

private def goals : Milestone Nat Nat :=
  ⟨[3,1,3,2],fun n k => n ≥ k⟩

#guard ((goals.system game).replay [1,5,2]).isNone
#guard goals.activeKeys 4 == [3,1,2]
#guard match (goals.system game [2,2]).replay [4,3,2,3] with
  | none => false
  | some c => c.state == (3,[2,3,1]) && c.signals ==
      [.source 0,.source 4,.first 3,.first 1,.again 2,.source 4,.source 3,
       .source 3,.source 2,.lost 3,.source 2,.source 3,.again 3]

-- Each key gets one first reward if the maximum ever reaches it.
private def check (n : Nat) : Bool :=
  let xs := (List.range 5).map fun i => n / 5^i % 5
  match (goals.system game).replay xs with
  | none => false
  | some c =>
    let pairs := (0 :: xs).zip xs
    let awards := c.signals.filterMap Milestone.Event.reward
    c.state.2 == awards &&
    c.signals.filterMap Milestone.Event.original == pairs.flatMap (fun p => [p.1,p.2]) &&
    [1,2,3].all fun k =>
      let up := pairs.countP fun p => p.1 < k && p.2 ≥ k
      let down := pairs.countP fun p => p.1 ≥ k && p.2 < k
      awards.count k == (if xs.any (· ≥ k) then 1 else 0) &&
      c.signals.count (.again k) == up - 1 && c.signals.count (.lost k) == down

#guard (List.range 3125).all check

private def rules (_ : Nat) : Standing Nat where
  low := 0
  initial := 1
  high := 2
  weight := fun n => if n % 2 == 0 then 1 else -1

private def both : Milestone (Standing.Index rules) Unit :=
  ⟨[()],fun s _ => (s.read 0).level ≥ 2 && (s.read 1).level ≥ 2⟩

-- A gain and a loss in the same scene never satisfy both tracks at the boundary.
#guard match (both.system (Standing.Index.system rules)).replay
    [[(1,0)],[(0,0),(1,1)],[(1,2)],[(0,1)],[(0,2)]] with
  | none => false
  | some c => c.signals.filter (fun e => e.original.isNone) == [.first (),.lost (),.again ()]

end GamelibTest.Milestone
