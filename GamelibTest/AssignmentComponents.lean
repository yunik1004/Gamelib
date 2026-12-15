import Gamelib.Verification.Assignment.Components

namespace GamelibTest.AssignmentComponents
open Gamelib.Assignment

#guard minimizeComponents (fun a b : Nat => a < b) id [] == some ([],0)
#guard minimizeComponents (fun a b : Nat => a < b) id [[0],[],[1]] == none
#guard minimizeComponents (fun a b : Nat => a < b) id [[2],[1]] == none

-- Only the earlier-to-later direction constrains the original assignment.
private def check (mask offset : Nat) : Bool :=
  let allowed := fun a b => mask.testBit (3*a+b)
  let cost := fun a : Nat => (a + offset) % 3
  let rows := [[0,1],[1,2],[2,0],[0,0,2]]
  minimizeComponents allowed cost rows == minimizeWith allowed rows [] (.additive cost)

#guard (List.range 512).all fun mask => (List.range 3).all (check mask)

-- Row 2 links rows 0 and 3. The other group occupies rows 1 and 4.
private def allowed (a b : Nat) :=
  !([(0,2),(2,3),(1,4)].contains (a,b))

#guard minimizeComponents allowed (fun n => if n < 5 then 0 else 1)
  [[0,5],[1,6],[2,7],[3,8],[4,9]] == some ([0,1,7,3,9],2)

end GamelibTest.AssignmentComponents
