import Gamelib.Verification.Assignment.Shared
import Gamelib.Verification.Assignment.Optimization.Minimum

namespace SelectionSharedTest
open Gamelib

private def uses (i : Nat) := if i < 2 then [0,0] else [0,1,i]

#guard Assignment.sharedKeys uses [3,2,3,0] == [0,1,3,2]
#guard Assignment.forcedKeys uses [[0,1],[2,3],[3,2]] == [0,1]
#guard Assignment.forcedKeys uses [[],[2],[0]] == [0,1,2]
#guard (Assignment.Objective.shared uses (· + 1)).score [2,3,2] == 10
#guard (Assignment.Objective.shared uses (· + 1)).bound [2] [[2,3],[3,2]] == 6
#guard (Assignment.minimizeWith (fun _ _ : Nat => true) [[]] []
  (.shared uses id)).isNone
#guard Assignment.minimizeWith (fun _ _ : Nat => true) [] []
  (.shared uses id) == some ([],0)

-- Assign each of the eight possible selections a cost from 1 to 3.
-- Compare the first minimum in candidate order, including ties across branches.
private def firstMinimum (code : Nat) : Bool :=
  let choices := [[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,0],[1,1,1]]
  let price := fun xs : List Nat => code / 3^(xs.foldl (fun n x => 2*n+x) 0) % 3 + 1
  let objective : Assignment.Objective Nat :=
    ⟨price,fun _ _ => 1,by intros; unfold price; omega⟩
  let expected := do
    let n ← (choices.map price).min?
    let xs ← choices.find? fun xs => price xs == n
    return (xs,n)
  Assignment.minimizeWithin (fun _ _ => true) (List.replicate 3 [0,1]) [] [] objective == expected

example : ((List.range (3^8)).all firstMinimum) = true := by native_decide

-- A rejected low score cannot replace a feasible assignment.
#guard Assignment.minimizeWithin (fun _ _ : Nat => true) [[5,0,3,1],[0,1]] [] []
  (.additive id) (fun xs => xs.sum ≥ 3) == some ([3,0],3)

private def exactKeys (n : Nat) := Assignment.Limit.distinct uses ⟨n,n,Nat.le_refl n⟩

#guard (exactKeys 0).measure.score [] == 0
#guard (exactKeys 1).measure.score [0,1] == 0
#guard (exactKeys 3).measure.bound [2] [[2,3]] == 0
#guard (exactKeys 2).measure.bound [2] [[2,3]] == 1
#guard (exactKeys 4).measure.bound [2] [[0,1]] == 1
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) [[2,3],[2,3]] []
  [exactKeys 4] (.additive id)) == some ([2,3],5)
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) (List.replicate 64 [0,1]) []
  [exactKeys 2] (.additive id)).isNone
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) (List.replicate 64 [2,3]) []
  [exactKeys 1] (.additive id)).isNone

-- Every row offers two different keys but can contribute only one of them.
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true)
  ((List.range 64).map fun i => [2*i,2*i+1]) []
  [.distinct (fun i => [i]) ⟨65,65,by decide⟩] (.additive id)).isNone
#guard (exactKeys 4).measure.bound [] [[2,3]] == 1
#guard (exactKeys 4).measure.bound [] [[2,3],[2,3]] == 0

-- Without the resource forced by the last row, every earlier branch looks cheaper.
#guard (Assignment.minimizeWith (fun _ _ : Nat => true)
  (List.replicate 63 [0,1] ++ [[2,3]]) []
  (.shared uses (fun k => if k < 2 then 1 else 0))).map Prod.snd == some 2

end SelectionSharedTest
