import Gamelib.AI.Belief

namespace GamelibTest.Belief
open Gamelib

private def fog : Belief Nat := ⟨[1,2,3,4]⟩
private def odd := fog.observe (· % 2) 1
private def near := fog.observe (fun n => decide (n < 3)) true

#guard odd.worlds == [1,3]
#guard (odd.share near).worlds == [1]
#guard (odd.predict (fun n => [n,n+2])).worlds == [1,3,5]
#guard (odd.observe (· % 2) 0).worlds == []

private def attacks (_ : Nat) (guards : Nat × Nat) : List Nat :=
  if guards.1 == guards.2 then [] else [0,1]
private def cover (base : Nat) (guards : Nat × Nat) (attack : Nat) :=
  base+attack == guards.1 || base+attack == guards.2
private def plans := [(1,1),(1,3),(2,1),(1,2)]

#guard odd.secure? attacks cover plans == none
#guard (odd.share near).secure? attacks cover plans == some (2,1)
#guard (odd.share near).secure? attacks cover plans.reverse == some (1,2)
#guard !(odd.share near).secure attacks cover (1,1)
#guard (Belief.mk []).secure? attacks cover plans == none
#guard (odd.share near).secure? attacks cover [] == none

end GamelibTest.Belief
