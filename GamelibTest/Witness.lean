import Gamelib.Verification.Witness
import Gamelib.Verification.Generation

namespace GamelibTest.Witness
open Gamelib

private def maze : Model Nat := ⟨[0,1,2,3,4], fun s => match s with
  | 0 => [1,2,4]
  | 1 => [0,2]
  | 2 => [3]
  | 3 => [2]
  | _ => []⟩
private def done (s : Nat) := s == 4

#guard maze.softlock 0 done == some ⟨[2],[2,3]⟩
#guard maze.softlock 2 done == some ⟨[],[2,3]⟩
#guard (maze.softlock 4 done).isNone
#guard !(maze.trapped 0 done ⟨[3],[2,3]⟩)
#guard !(maze.trapped 0 done ⟨[2],[2]⟩)
#guard !(maze.trapped 0 done ⟨[4],[4]⟩)

private def optional : Model Nat := ⟨[0,1,2], fun s =>
  if s == 0 then [1] else if s == 1 then [1,2] else []⟩
#guard (optional.softlock 0 (· == 2)).isNone
#guard (optional.avoiding 0 (· == 2)).any fun l =>
  l.stem == [0] && l.loop == [1] && l.read 1000000 == 1
#guard (optional.avoiding 2 (· == 1)).any fun l => l.loop == [2]
#guard (optional.avoiding 8 (· == 2)).isNone
#guard (({optional with states := [0,1]}).softlock 0 (· == 1)).isNone

example (i : Nat) (l : Lasso Nat) (h : optional.avoiding 0 (· == 2) = some l) :
    l.read i ≠ 2 := by
  simpa using Model.avoiding_never h i

private def consistent (mask : Nat) :=
  let nodes := [0,1,2]
  let m : Model Nat := ⟨nodes,fun s => nodes.filter fun t => mask.testBit (3*s+t)⟩
  let goal := fun s : Nat => s == 2
  let optionalLoop := m.avoiding 0 goal
  let lock := m.softlock 0 goal
  (lock.isNone == m.playable 0 goal) &&
  (m.holds 0 (.af (.atom goal)) == some optionalLoop.isNone) &&
  optionalLoop.all fun l => l.follows m && !l.holds (.eventually (.atom goal))

#guard (List.range 512).all consistent

end GamelibTest.Witness
