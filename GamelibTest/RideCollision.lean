import Gamelib.Physics.RideCollision

namespace GamelibTest.RideCollision
open Gamelib.Motion Gamelib.Motion.Jump

private def lift : MovingPlatform Nat :=
  ⟨⟨0,-1,⟨1,3,by decide⟩⟩,fun n => (n,5*(n : Int))⟩
private def ride : Ride Nat := ⟨lift,1/3,5/3,by change (1 : Rat) ≤ 5/3 ∧ (5 : Rat)/3 ≤ 3; grind⟩
private def box : Box := ⟨1,1⟩
private def roof (height : Int) := Trajectory.stationary ⟨⟨20,1⟩,(0,height)⟩
private def wall (x : Int) := Trajectory.stationary ⟨⟨1,20⟩,(x,0)⟩

#guard ride.blockers box 0 1 [(0,roof 5)] == [(0,3/5)]
#guard ride.blockers box 0 (3/5) [(0,roof 5)] == []
#guard ride.blockers box 0 (1/3) [(0,roof 3)] == []
#guard ride.blockers box 0 1 [(0,roof 3)] == [(0,1/3)]
#guard ride.blockers box 0 1 [(0,roof (-3))] == []
#guard ride.blockers box 0 4 [(0,roof 13)] == [(0,11/5)]
#guard ride.blockers box 2 4 [(0,wall 5)] == [(0,2/3)]
#guard ride.blockers box 2 4 [(0,wall 6)] == []
#guard ride.blockers box 2 4 [(0,wall 5),(1,roof 5),(2,roof 5)] == [(1,3/5),(2,3/5)]
#guard ride.blockers box (-2) 4 [(0,wall 0)] == [(0,1/3)]
#guard ride.blockers box 0 1000000000 ([] : List (Nat × Trajectory)) == []
#guard ride.blockers box 0 3 [(0,Trajectory.linear ⟨⟨20,1⟩,(0,9)⟩ (0,-2))] == [(0,1)]
#guard ride.blockers box 0 3 [(0,Trajectory.linear ⟨⟨1,1⟩,(2,-2)⟩ (1,5))] == []
#guard ride.blockers ⟨0,1⟩ 0 1 [(0,roof 5)] == []

-- The rising rider and a descending roof close a known vertical gap.
private def compare : Bool := Id.run do
  for height in [5:23] do
    for speed in [:4] do
      let obstacle := Trajectory.linear ⟨⟨20,1⟩,(0,height)⟩ (0,-(speed : Int))
      let entry : Rat := ((height : Rat)-2)/(5+speed)
      for k in [:15] do
        let limit : Rat := (k : Rat)/3
        let expected := if entry < limit then [(0,entry)] else []
        if ride.blockers box 0 limit [(0,obstacle)] != expected then return false
  return true

#guard compare

end GamelibTest.RideCollision
