import Gamelib.Physics.BodyDynamics

namespace GamelibTest.BodyDynamics
open Gamelib Gamelib.Motion

private def origin : Vector3 := ⟨0,0,0⟩
private def arm : Vector3 := ⟨1,0,0⟩
private def kick : Vector3 := ⟨0,2,0⟩
private def free : DynamicBody := {}
private def fixed : DynamicBody := {inverseMass := 0,inverseInertia := 0}
private def moved := free.advance 1 kick arm
#guard fixed.advance 1 kick arm == fixed
#guard free.advance 0 kick arm == free
#guard free.advance (-1) kick arm == free
#guard moved.pose.position == kick && moved.spin == ⟨0,0,2⟩
#guard moved.pose.rotation.rotate arm == ⟨0,1,0⟩
#guard (free.impulse origin kick).spin == origin

private def other : DynamicBody := {pose := {position := ⟨6,0,0⟩},inverseMass := 2}
#guard (free.pin other origin origin).1.pose.position == ⟨2,0,0⟩
#guard (free.pin other origin origin).2.pose.position == ⟨2,0,0⟩
private def pins : List (Pin Nat) :=
  [{a := 0,b := 1,u := arm,v := origin},{a := 0,b := 2,u := kick,v := origin}]
private def bodies (i : Nat) := if i = 0 then fixed else free
#guard (Pin.solve? pins bodies 0).isNone
#guard (Pin.solve? pins (fun _ => fixed) 2).isNone
#guard (Pin.solve? pins bodies 1).isSome
#guard (Pin.solve? pins (fun _ => free) 1).isNone

end GamelibTest.BodyDynamics
