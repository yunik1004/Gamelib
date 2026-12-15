import Gamelib.Physics.RideCollision

namespace GamelibTest.Impact
open Gamelib.Motion Gamelib.Motion.Jump

private def actor : Body := ⟨⟨1,1⟩,(0,0)⟩
private def wall : Body := ⟨⟨1,10⟩,(5,0)⟩
private def corner : Body := ⟨⟨1,1⟩,(5,5)⟩
private def half : Restitution := ⟨1/2,by grind⟩
private def response (b : Body) (v w : Point) (e : Restitution) :=
  (actor.impact? v b w).bind fun h => h.outgoing? e

#guard (Restitution.of? (-1/2)).isNone
#guard (Restitution.of? (3/2)).isNone
#guard (Restitution.of? 0).isSome
#guard (Restitution.of? 1).isSome
#guard response wall (6,3) (0,0) .slide == some (0,3)
#guard response wall (6,3) (0,0) half == some (-3,3)
#guard response wall (6,3) (0,0) .elastic == some (-6,3)
#guard response wall (6,3) (1,2) half == some (-3/2,3)
#guard response wall (6,3) (1,2) .slide == some (1,3)
#guard response corner (6,6) (0,0) half == some (-3,-3)
#guard response corner (6,6) (0,0) .slide == some (0,0)
#guard response wall (3,1) (0,0) half == none
#guard response wall (6,0) (6,0) half == none
#guard ((actor.impact? (1,0) actor (0,0)).map Impact.penetrating) == some true
#guard response actor (1,0) (0,0) half == none

private def lift : MovingPlatform Nat :=
  ⟨⟨0,-1,⟨1,3,by decide⟩⟩,fun n => (n,5*(n : Int))⟩
private def ride : Ride Nat := ⟨lift,1/3,5/3,by change (1 : Rat) ≤ 5/3 ∧ (5 : Rat)/3 ≤ 3; grind⟩
private def roof := Trajectory.linear ⟨⟨20,1⟩,(0,6)⟩ (0,-1)
private def hit := ride.impact? actor.box 1 2 roof 0
#guard hit.map Impact.time == some (2/3)
#guard (hit.bind fun h => h.outgoing? half) == some (2,-4)
#guard (hit.bind fun h => h.outgoing? .slide) == some (2,-1)

private def compare : Bool := Id.run do
  for i in [:15] do
    for k in [:15] do
      for side in [(-1 : Int),1] do
        let a := (i : Int)-7
        let b := (k : Int)-7
        let surface := {wall with center := (5*side,0)}
        let expected := if (a-b)*side > 3 then some (((3*b-a : Int) : Rat)/2,(2 : Rat)) else none
        if response surface (a,2) (b,0) half != expected then return false
  return true

#guard compare

end GamelibTest.Impact
