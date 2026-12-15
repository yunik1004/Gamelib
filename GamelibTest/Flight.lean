import Gamelib.Physics.Flight

namespace GamelibTest.Flight
open Gamelib.Motion Gamelib.Motion.Jump

private def flight : Flight := ⟨⟨6,2⟩,steer 4 [],⟨1,1⟩⟩
private def shelf : Platform String := ⟨"shelf",8,⟨21,23,by decide⟩⟩
private def wall : Body := ⟨⟨1,20⟩,(4,0)⟩
private def ceiling : Body := ⟨⟨10,1⟩,(0,6)⟩
private def support : Body := ⟨⟨1,1⟩,(22,7)⟩
private def later : Body := ⟨⟨1,20⟩,(25,0)⟩
private def tangent : Body := ⟨⟨20,1⟩,(12,15)⟩
private def solid (b : Body) := [(0,b)]

#guard flight.blockers (solid wall) 0 == []
#guard flight.blockers ([] : List (Nat × Body)) 2000000000 == []
#guard flight.blockers [(0,later),(1,wall),(2,ceiling)] 7 == [(1,1/2),(2,1/2)]
#guard flight.blockers (solid ceiling) 2000000000 == [(0,1/2)]
#guard flight.blockers (solid tangent) 7 == []
#guard flight.blockers (solid (flight.body 0)) 1 == [(0,0)]
#guard flight.blockers (solid support) 6 == [(0,11/2)]
#guard flight.blockers (solid later) 6 == [(0,23/4)]
#guard flight.blockers (solid {wall with box := ⟨0,1⟩}) 1 == []

private def lands (b : Body) :=
  (flight.safeLandings (solid b) 7 [shelf]).map fun (p,t) => (p.id,t)

#guard lands support == [("shelf",6)]
#guard lands later == [("shelf",6)]
#guard lands tangent == [("shelf",6)]
#guard lands wall == []
#guard lands ceiling == []
#guard lands {support with center := (22,8)} == []
#guard (flight.safeLandings (solid support) 5 [shelf]).isEmpty

-- Compare the early exit against collecting all sweep intervals over the flight.
private def reference (f : Flight) (scene : List (Nat × Body)) : List (Nat × Rat) := Id.run do
  let mut best : Rat := 9
  let mut hits := []
  for n in [:8] do
    for (id,b) in scene do
      if let some (entry,_) := (f.body n).sweep (f.delta n) b (0,0) then
        let time := (n : Rat) + entry
        if time < best then
          hits := []
          best := time
        if time == best then hits := (id,time) :: hits
  return hits.reverse

private def compare : Bool := Id.run do
  for dx in [:9] do
    for dy in [:10] do
      for change in [:8] do
        let f := {flight with x := steer (-3) [(change,(dx : Int)-3)]}
        let scene := [(1,support),(2,{wall with center := ((dy : Int)-4,5)}),
                      (3,{ceiling with center := (4,(dy : Int)+5)})]
        if f.blockers scene 8 != reference f scene then return false
  return true

#guard compare

end GamelibTest.Flight
