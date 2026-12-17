import Gamelib.Presentation.PoseBlend

namespace GamelibTest.PoseBlend
open Gamelib Gamelib.Animation

private def turn : Rotation3 := { q := ⟨0,0,0,1⟩ }
private def walk : BlendTree String Nat :=
  .leaf fun tick _ => {position := ⟨tick,0,0⟩}
private def raiseArm : BlendTree String Nat :=
  .leaf fun _ _ => ⟨⟨0,8,0⟩,turn⟩
private def masked := BlendTree.mix (fun (tick : Nat) bone =>
  if bone = "arm" then (tick : Rat) / 4 else -1) walk raiseArm

#guard masked.sample 0 "arm" == walk.sample 0 "arm"
#guard masked.sample 5 "arm" == raiseArm.sample 5 "arm"
#guard masked.sample 5 "leg" == walk.sample 5 "leg"
#guard (masked.sample 2 "arm").position == ⟨1,4,0⟩
#guard (masked.sample 2 "arm").rotation.rotate ⟨1,0,0⟩ == ⟨0,1,0⟩
#guard ((BlendTree.mix (fun _ _ => 1/4) walk masked).sample 2 "arm").position == ⟨7/4,1,0⟩

-- Both skew directions defer work for each interior node. A repeated
-- half blend of coincident poses keeps the rational coordinates small.
private def deep (left : Bool) : BlendTree String Nat :=
  (List.range 30000).foldl (fun tree _ =>
    if left then .mix (fun _ _ => 1/2) tree walk
    else .mix (fun _ _ => 1/2) walk tree) walk

#guard (deep true).sample 4 "arm" == walk.sample 4 "arm"
#guard (deep false).sample 4 "arm" == walk.sample 4 "arm"

private def zero : Vector3 := ⟨0,0,0⟩
private def chain : TwoBone := ⟨zero,⟨5,0,0⟩,⟨10,0,0⟩⟩

#guard chain.solve? ⟨6,0,0⟩ ⟨2,1,0⟩ == some ⟨zero,⟨3,4,0⟩,⟨6,0,0⟩⟩
#guard chain.solve? ⟨6,0,0⟩ ⟨2,0,-1⟩ == some ⟨zero,⟨3,0,-4⟩,⟨6,0,0⟩⟩
#guard chain.solve? chain.tip zero == some chain
#guard chain.solve? zero ⟨0,3,4⟩ == some ⟨zero,⟨0,3,4⟩,zero⟩
#guard (chain.solve? ⟨6,0,0⟩ ⟨3,0,0⟩).isNone
#guard (chain.solve? ⟨11,0,0⟩ ⟨0,1,0⟩).isNone
-- The target is reachable over the reals, but the elbow height is √24.
#guard (chain.solve? ⟨2,0,0⟩ ⟨0,1,0⟩).isNone
#guard
  let arm : TwoBone := ⟨⟨1,2,0⟩,⟨4,2,0⟩,⟨8,2,0⟩⟩
  arm.solve? ⟨6,2,0⟩ ⟨1,3,0⟩ == some ⟨arm.root,⟨14/5,22/5,0⟩,⟨6,2,0⟩⟩ &&
    (arm.solve? arm.root zero).isNone

private def target : Vector3 := ⟨2,0,0⟩
private def up : Vector3 := ⟨0,1,0⟩
#guard chain.solveRadical? target up == some ⟨⟨1,0,0⟩,up,24⟩
#guard (chain.solveRadical? target zero).isNone
#guard (chain.solveRadical? ⟨11,0,0⟩ up).isNone
#guard chain.solveApprox? target up 1000 (1/200) ==
  some ⟨zero,⟨1,9797/2000,0⟩,target⟩
#guard (chain.solveApprox? target up 100 (1/200)).isNone
#guard (chain.solveApprox? target up 0 1).isNone
#guard (chain.solveApprox? chain.tip zero 1 (-1)).isNone
#guard chain.solveApprox? chain.tip zero 1 0 == some chain
#guard chain.solveApprox? ⟨6,0,0⟩ up 1 0 == chain.solve? ⟨6,0,0⟩ up

-- Every integral distance in reach has a radical solution.
#guard (List.range 12).all fun d =>
  (chain.solveRadical? ⟨d,0,0⟩ up).isSome == (d ≤ 10)

end GamelibTest.PoseBlend
