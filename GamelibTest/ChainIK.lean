import Gamelib.Presentation.ChainIK

namespace GamelibTest.ChainIK
open Gamelib Gamelib.Animation.MotionChain

private def links : List (Link Nat) :=
  (List.range 3).map fun i => {bone := i, offset := ⟨1,0,0⟩, maxSwingSq := 2}
private def solution := autoSolve? links {} ⟨1,1,1⟩ 0 1
#guard solution.isSome
#guard (tip links {} (solution.getD fun _ => .identity)).position == ⟨1,1,1⟩
#guard (autoSolve? links {} ⟨1,1,1⟩ 0 0).isNone
#guard (autoSolve? links {} ⟨4,0,0⟩ 1 0).isSome
#guard (autoSolve? links {} ⟨4,0,0⟩ (99/100) 2).isNone
#guard (autoSolve? (links.map fun l => {l with maxSwingSq := 0}) {} ⟨1,1,1⟩ 0 2).isNone
#guard (autoSolve? links {} ⟨3,0,0⟩ (-1) 1).isNone
#guard (autoSolve? ([] : List (Link Nat)) {} ⟨0,0,0⟩ 0 1).isSome

private def target : Vector3 := ⟨3/5,4/5,0⟩
private def pose := refinePose (links.take 1) {} target (fun _ => .identity) [1/2]
#guard (pose.run 0).rotate ⟨1,0,0⟩ == target
#guard pose.run 7 == .identity

end GamelibTest.ChainIK
