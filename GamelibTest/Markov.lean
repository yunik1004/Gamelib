import Gamelib.Verification.Markov

namespace GamelibTest.Markov
open Gamelib

private def retry : Chain Bool := ⟨[false,true],fun s =>
  if s then .certain true else .percent [(true,25),(false,75)]⟩
#guard retry.hitting id == some [(false,⟨1,some 4⟩),(true,⟨1,some 0⟩)]
#guard retry.stationary == some [(false,0),(true,1)]
#guard retry.invariantLaw (fun s => if s then 1 else 0)
#guard !retry.invariantLaw (fun _ => 1/2)
private def trap : Chain Nat := ⟨[0,1,2],fun s =>
  if s == 0 then .percent [(0,50),(1,10),(2,40),(3,0)] else .certain s⟩
#guard trap.hitting (· == 1) == some [(0,⟨1/5,none⟩),(1,⟨1,some 0⟩),(2,⟨0,none⟩)]
#guard trap.stationary == none
#guard ({trap with states := [0,1]}).hitting (· == 1) == none
private def alternating : Chain Bool := ⟨[true,false],fun s => .certain (!s)⟩
#guard alternating.stationary == some [(true,1/2),(false,1/2)]
#guard alternating.hitting id == some [(true,⟨1,some 0⟩),(false,⟨1,some 1⟩)]

#guard retry.byStep false id 3 == some #[0,1/4,7/16,37/64]
#guard alternating.byStep true id 3 == some #[1,1,1,1]
#guard alternating.byStep false id 0 == some #[0]
#guard trap.byStep 8 (· == 1) 1 == none
#guard trap.passage (· == 1) ==
  some [(0,⟨1/5,2,some 2⟩),(1,⟨1,0,some 0⟩),(2,⟨0,0,none⟩)]

-- Half the runs fail immediately. All successful runs take two steps.
private def fork : Chain Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => .percent [(1,50),(3,50)]
  | 1 => .certain 2
  | _ => .certain s⟩
#guard ((fork.passage (· == 2)).bind (·.lookup 0)) == some ⟨1/2,3/2,some 2⟩
#guard ((fork.hitting (· == 2)).bind (·.lookup 0)) == some ⟨1/2,none⟩
#guard fork.byStep 0 (· == 2) 3 == some #[0,0,1/2,1/2]
#guard ({fork with states := [0,1,2]}).passage (· == 2) == none
#guard (retry.passage id).any fun xs => xs.lookup false == some ⟨1,4,some 4⟩

end GamelibTest.Markov
