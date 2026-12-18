import Gamelib.Physics.BodyConstraints

namespace GamelibTest.BodyConstraints
open Gamelib Gamelib.Motion

private def swing : RigidSweep := ⟨{}, {rotation := {q := ⟨0,0,0,1⟩}}⟩
private def wall : RigidSweep := ⟨{},{}⟩
private def blades : List (Sphere Nat) :=
  [⟨1,⟨2,0,0⟩,1/2,by decide +kernel⟩,⟨2,⟨2,0,0⟩,1/2,by decide +kernel⟩]
private def targets : List (Sphere Bool) :=
  [{id := true, center := ⟨0,3,0⟩, radius := 1/2},{id := false, center := ⟨0,2,0⟩, radius := 0}]

#guard swing.atTime (-2) == swing.start && swing.atTime 2 == swing.stop
#guard [0,1].all fun t => (contactsAt swing wall blades targets t).isEmpty
#guard contactsAt swing wall blades targets (1/2) ==
  [(1,true),(1,false),(2,true),(2,false)]
#guard
  let links : List (Link Nat) :=
    [⟨0,⟨2,0,0⟩,1,⟨0,2,0⟩,⟨0,0,by decide +kernel⟩⟩,
     ⟨1,⟨0,2,0⟩,2,⟨0,0,0⟩,⟨1,4,by decide +kernel⟩⟩]
  let poses := fun (t : Rat) (i : Nat) => if i = 0 then swing.atTime t else ({} : Rigid3)
  (brokenLinks links (poses (1/2))).isEmpty &&
    (brokenLinks links (poses 0)).map (·.left) == [0]

end GamelibTest.BodyConstraints
