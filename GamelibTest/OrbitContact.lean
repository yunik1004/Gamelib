import Gamelib.Physics.OrbitContact

namespace GamelibTest.OrbitContact
open Gamelib.Motion

-- The centers coincide only at t² = 1/2.
private def path : OrbitContact :=
  {arm := 5,target := ⟨3,4,0⟩,distance := 0,power := 1}

#guard path.first? 0 == some (0,1)
#guard path.first? 10 == some (724/1024,725/1024)
#guard path.clearThrough (724/1024) && !path.clearThrough (725/1024)
#guard {path with distance := 5}.first? 10 == some (0,0)
#guard {path with target := ⟨0,5,0⟩}.first? 2 == some (3/4,1)
#guard {path with target := ⟨3,4,1⟩}.first? 32 == none
#guard {path with slope := -1}.first? 10 == none
#guard {path with slope := -1,target := ⟨3,-4,0⟩}.first? 10 == path.first? 10
#guard {path with power := 2}.first? 8 == some (203/256,204/256)
#guard {path with slope := 0}.first? 10 == none

end GamelibTest.OrbitContact
