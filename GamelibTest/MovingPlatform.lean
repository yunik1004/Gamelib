import Gamelib.Physics.MovingPlatform

namespace GamelibTest.MovingPlatform
open Gamelib.Motion Gamelib.Motion.Jump

private def rider : Flight := ⟨⟨2,0⟩,steer 4 [],⟨1,1⟩⟩
private def lift : MovingPlatform Nat :=
  ⟨⟨0,-1,⟨1,3,by decide⟩⟩,fun t => (t,5*(t : Int))⟩
private def slow : MovingPlatform Nat :=
  ⟨⟨1,-1,⟨1,3,by decide⟩⟩,fun t => (t,4*(t : Int))⟩
private def tie : MovingPlatform Nat := {lift with id := 2}
private def hits (ps : List (MovingPlatform Nat)) (deadline : Nat) :=
  (rider.movingLandings ps deadline).map fun (p,t) => (p.id,t)

#guard lift.contact? rider 0 == some (1/3)
#guard hits [lift] 0 == []
#guard hits [slow,lift,tie] 1 == [(0,1/3),(2,1/3)]
#guard hits [slow] 1 == [(1,1/2)]
#guard hits [{lift with offset := fun t => (2*(t : Int),5*(t : Int))}] 2 == []
#guard hits [{lift with height := 0}] 1 == []
#guard hits [{lift with offset := fun t => (t,3*(t : Int))}] 1 == [(0,1)]
#guard hits [{lift with offset := fun t => (t,2*(t : Int))}] 3 == []
#guard hits [] 2000000000 == []
#guard hits [lift] 2000000000 == [(0,1/3)]

private def support := Trajectory.linear ⟨⟨1,1⟩,(2,-2)⟩ (1,5)
private def wall (x : Int) := Trajectory.stationary ⟨⟨1,10⟩,(x,0)⟩
#guard (rider.safeMovingLandings [lift] [(0,support)] 1).length == 1
#guard (rider.safeMovingLandings [lift] [(0,wall 3)] 1).isEmpty
#guard (rider.safeMovingLandings [lift] [(0,wall 4)] 1).length == 1

-- Miss the first crossing, then catch the same platform after a reversal.
private def returnTrip : MovingPlatform Nat :=
  ⟨⟨3,-1,⟨11,13,by decide⟩⟩,fun n => (0,if n % 2 == 0 then 2*(n : Int) else 2*(n : Int)+1)⟩
#guard hits [returnTrip] 2 == []
#guard hits [returnTrip] 3 == [(3,3)]

-- A uniformly translating platform is fixed in a frame moving at its velocity.
private def compare : Bool := Id.run do
  for dx in [:7] do
    for dy in [:9] do
      for y in [:13] do
        for change in [:5] do
          let vx := (dx : Int)-3
          let vy := (dy : Int)-4
          let f : Flight := ⟨⟨5,2⟩,steer (-2) [(change,3)],⟨1,1⟩⟩
          let p : Platform Nat := ⟨0,(y : Int)-5,⟨-3,5,by decide⟩⟩
          let m : MovingPlatform Nat := ⟨p,fun n => (vx*n,vy*n)⟩
          let j : Jump := ⟨5-vy,2⟩
          let expected := (j.sweptContact? (fun n => f.x n - vx*n) 12 p).map
            (j.crossingTime p.height)
          if (f.movingLandings [m] 12).head?.map Prod.snd != expected then return false
  return true

#guard compare

end GamelibTest.MovingPlatform
