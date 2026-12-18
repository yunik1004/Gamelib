import Gamelib.Presentation.GuidedIK

namespace GamelibTest.GuidedIK
open Gamelib Gamelib.Animation Gamelib.Animation.GuidedIK

private def origin : Vector3 := ⟨0,0,0⟩
private def arm (n : Rat) : TwoBone := ⟨⟨10,0,0⟩,⟨10+n,0,0⟩,⟨10+2*n,0,0⟩⟩
private def chain : List Span :=
  [.pair ⟨2,0,0⟩ (arm 2) ⟨0,1,0⟩, .single ⟨2,0,1⟩ 1,
   .pair ⟨4,0,1⟩ (arm 3) ⟨2,-1,1⟩]

-- Five links, two independent radicals and a change of bend direction.
#guard match solve? 100 origin chain with
  | some [some a,none,some b] =>
    a.bend == ⟨⟨1,0,0⟩,⟨0,1,0⟩,3⟩ && a.box.y.first == 173/100 &&
    a.box.y.last == 174/100 && b.bend == ⟨⟨3,0,1⟩,⟨0,-1,0⟩,8⟩ &&
    b.box.y.first == -283/100 && b.box.y.last == -282/100
  | _ => false
#guard (solve? 0 origin chain).isNone
#guard (solve? 1 origin (chain ++ [.single origin 16])).isNone
#guard (solve? 1 origin (chain ++ [.single origin 17])).isSome
#guard (solve? 1 origin (chain ++ [.pair origin (arm 1) ⟨0,1,0⟩])).isNone
#guard (solve? 1 origin [.pair ⟨2,0,0⟩ (arm 2) origin]).isNone
#guard (solve? 0 origin []).isSome

end GamelibTest.GuidedIK
