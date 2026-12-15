import Gamelib.Physics.Flight

namespace GamelibTest.Trajectory
open Gamelib.Motion Gamelib.Motion.Jump

private def flight : Flight := ⟨⟨6,2⟩,steer 4 [],⟨1,1⟩⟩
private def shelf : Platform Nat := ⟨1,8,⟨21,23,by decide⟩⟩
private def wall : Body := ⟨⟨1,20⟩,(10,0)⟩
private def incoming := Trajectory.linear wall (-6,0)
private def outgoing := Trajectory.linear wall (4,0)
private def falling := Trajectory.linear ⟨⟨20,1⟩,(0,11)⟩ (0,-4)
private def reverses : Trajectory := ⟨wall.box,fun n => (10 + steer (-4) [(2,4)] n,0)⟩

#guard flight.path.blockers [(0,incoming),(1,falling)] 1 == [(0,4/5),(1,4/5)]
#guard flight.path.blockers [(0,outgoing)] 7 == []
#guard flight.path.blockers [(0,reverses)] 3 == []
#guard flight.path.blockers [(0,reverses)] 4 == [(0,3)]
#guard (flight.safeLandingsWith [(0,incoming)] 7 [shelf]).isEmpty
#guard (flight.safeLandingsWith [(0,outgoing)] 7 [shelf]).length == 1
#guard (flight.safeLandingsWith [(0,Trajectory.linear wall (0,0))] 7 [shelf]).isEmpty

-- At relative speed 2, an initial center separation of 13 gives entry at 5.5.
private def gate (x : Int) := Trajectory.linear {wall with center := (x,0)} (2,0)
#guard (flight.safeLandingsWith [(0,gate 13)] 7 [shelf]).length == 1
#guard (flight.safeLandingsWith [(0,gate 12)] 7 [shelf]).isEmpty

private def compare : Bool := Id.run do
  for a in [:11] do
    for b in [:11] do
      for d in [:16] do
        let v := (a : Int)-5
        let w := (b : Int)-5
        let actor := Trajectory.linear ⟨⟨1,1⟩,(0,0)⟩ (v,0)
        let obstacle := Trajectory.linear {wall with center := ((d : Int)+2,0)} (w,0)
        let expected : List (Nat × Rat) :=
          if (d : Int) < 6*(v-w) then [(0,(d : Rat)/((v-w : Int) : Rat))] else []
        if actor.blockers [(0,obstacle)] 6 != expected then return false
  return true

#guard compare

end GamelibTest.Trajectory
