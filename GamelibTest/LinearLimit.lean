import Gamelib.Core.LinearLimit

open Gamelib

private def solve (rows : List (LinearLimit Nat)) :=
  (LinearLimit.solve ⟨-2,3,by decide⟩ rows).toOption.map fun x => (x.first,x.last)
#guard solve [] == some (-2,3)
#guard solve [⟨0,0,0⟩] == some (-2,3)
#guard solve [⟨0,0,-1⟩] == none
#guard solve [⟨0,-3,2⟩,⟨1,5,4⟩] == some (-2/3,4/5)
#guard solve [⟨0,-3,-2⟩,⟨1,3,2⟩] == some (2/3,2/3)
#guard solve [⟨0,-1,-3⟩,⟨1,1,2⟩] == none
