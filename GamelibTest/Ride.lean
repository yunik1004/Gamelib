import Gamelib.Physics.Ride

namespace GamelibTest.Ride
open Gamelib.Motion Gamelib.Motion.Jump

private def flight : Flight := ⟨⟨2,0⟩,steer 6 [],⟨1,1⟩⟩
private def lift : MovingPlatform Nat :=
  ⟨⟨0,-1,⟨1,3,by decide⟩⟩,fun n => (steer (-1) [(1,1)] n,steer (-2) [(1,5)] n)⟩
private def tie : MovingPlatform Nat := {lift with id := 1, offset := fun n => (n,5*(n : Int))}
private def empty : List (Nat × Trajectory) := []
private def rides := flight.rides [lift,tie] empty 2
private def sample (t : Rat) (v : Rat := 0) :=
  rides.head?.bind fun r => r.position? t v

#guard rides.map (·.platform.id) == [0,1]
#guard rides.map (·.anchor) == [5/3,5/3]
#guard sample 0 == none
#guard sample (1/3) == some (2,2/3)
#guard sample (1/3) (-7) == some (2,2/3)
#guard sample 1 == some (8/3,4)
#guard sample (3/2) == some (13/6,3)
#guard rides.map (fun r => r.position? 2) == [some (5/3,2),some (11/3,9)]
#guard rides.map (fun r => r.edgeTime? 0) == [none,none]
#guard rides.map (fun r => r.edgeTime? 2) == [some 1,some 1]
#guard sample 1 2 == some (4,4)
#guard sample (101/100) 2 == none
#guard sample 1 (-1) == some (2,4)
#guard sample (101/100) (-1) == none
#guard (flight.rides [lift] empty 0).isEmpty
#guard (flight.rides [lift] [(0,Trajectory.stationary ⟨⟨1,8⟩,(3,0)⟩)] 1).isEmpty

private def compare : Bool := Id.run do
  for v in [:13] do
    let speed : Rat := ((v : Nat) : Rat) - 6
    for i in [:121] do
      let t : Rat := (i : Rat)/30
      let x := 5/3 + (t-1/3)*speed
      let offset := if t ≤ 1 then (t,5*t) else (2-t,7-2*t)
      let expected := if 1/3 ≤ t && 1 ≤ x && x ≤ 3 then some (x+offset.1,offset.2-1) else none
      if sample t speed != expected then return false
  return true

#guard compare

end GamelibTest.Ride
