import Gamelib.Verification.Rig

namespace GamelibTest.Inspection
open Gamelib

private def red : RGB := ⟨255, 0, 0⟩
private def image : ImageFacts := ⟨4, 4, 4, 3, some ⟨1, 1, 2, 2⟩, some red, 3⟩
#guard (ImageFacts.transparentMargin 1).test image
#guard !(ImageFacts.transparentMargin 2).test image
#guard !(ImageFacts.transparentMargin 1).test {image with ink := some ⟨1,1,0,2⟩}
#guard !(ImageFacts.transparentMargin 1).test {image with visible := 0}
#guard (ImageFacts.color red 0 3).test image
#guard !(ImageFacts.color red 0 3).test {image with opaqueCount := 2}
#guard !(ImageFacts.color red 0 3).test {image with visible := 17}

private def transparent : ImageFacts := ⟨4, 4, 0, 0, none, none, 0⟩
#guard transparent.consistent && !(ImageFacts.transparentMargin 0).test transparent
#guard ImageFacts.consistent {transparent with visible := 1, ink := some ⟨0,0,1,1⟩}
#guard !ImageFacts.consistent {transparent with visible := 1, ink := some ⟨0,0,2,2⟩}
#guard !ImageFacts.consistent {image with ink := some ⟨3,3,2,2⟩}
#guard !ImageFacts.consistent {image with dominant := none}
#guard !ImageFacts.consistent {image with dominantCount := 0}
#guard (ImageFacts.color ⟨254,1,0⟩ 1 3).test image
#guard !(ImageFacts.color ⟨254,1,0⟩ 0 3).test image

private def bounds : Box3 := ⟨⟨0,0,0⟩, ⟨1,1,0⟩⟩
private def mesh : MeshFacts :=
  ⟨4, [⟨"a","surface",some red,bounds,1⟩, ⟨"b","surface",none,bounds,1⟩]⟩
#guard (MeshFacts.fits bounds).test mesh
#guard !(MeshFacts.fits bounds).test ⟨0,[]⟩
#guard (MeshFacts.budget 4 2).test mesh && !(MeshFacts.budget 4 1).test mesh
#guard !(MeshFacts.materialColor "surface" red 0).test mesh
#guard (MeshFacts.component "a" "surface").test mesh

private def root : Bone := ⟨"root", none⟩
private def child : Bone := ⟨"child", some "root"⟩
private def rig : RigFacts := ⟨3, 1, 0, [child, root], []⟩
#guard RigFacts.skin.test rig
#guard !RigFacts.skin.test {rig with invalidWeights := 1}
#guard !RigFacts.skin.test {rig with bones := [child]}
#guard !RigFacts.skin.test {rig with bones := [root, root]}
#guard !RigFacts.skin.test {rig with bones := [child, ⟨"root", some "child"⟩]}

private def motion (times : List Nat) (varying := true) : Bool :=
  let track : KeyTrack := ⟨"child", "rotation", times, varying⟩
  let clip : MotionClip := ⟨"move", 100, [track]⟩
  (RigFacts.motion "move" "child" "rotation" times).test {rig with clips := [clip]}

#guard motion [0, 50, 100]
#guard motion [0, 0, 100]
#guard !motion [0, 100] false
#guard !motion []
#guard !motion [0]
#guard !motion [50, 0]
#guard !motion [0, 101]

end GamelibTest.Inspection
