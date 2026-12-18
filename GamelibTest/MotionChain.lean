import Gamelib.Presentation.MotionChain

namespace GamelibTest.MotionChain
open Gamelib Gamelib.Animation.MotionChain

private def chain : List (Link Nat) := (List.range 3).map fun i =>
  {bone := i, offset := ⟨1,0,0⟩, maxSwingSq := 2}
private def turn (j i : Nat) : Rotation3 :=
  if i = j then {q := ⟨1,0,0,1⟩} else .identity
private def goal : Vector3 := ⟨1,2,0⟩

#guard (tip chain {} (turn 1)).position == goal
#guard solve? chain {} goal 0 turn [0,1,2] == some 1
#guard solve? chain {} goal 2 turn [2,1,0] == some 2
#guard solve? chain {} goal (-1) turn [1] == none
#guard solve? (chain.map fun link => {link with maxSwingSq := 1}) {} goal 0 turn [1] == none
#guard solve? chain {} goal 0 turn [] == none
#guard
  let before : Rigid3 := ⟨⟨1,0,0⟩,turn 0 0⟩
  let after : Rigid3 := {position := ⟨1,2,0⟩}
  (rootDelta before after).position == ⟨2,0,0⟩ &&
    (before.compose (rootDelta before after)).point goal == after.point goal

end GamelibTest.MotionChain
