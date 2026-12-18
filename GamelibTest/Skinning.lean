import Gamelib.Presentation.Skinning

namespace GamelibTest.Skinning
open Gamelib Gamelib.Skinning

private def vertex : Vertex Bool := ⟨⟨3,0,0⟩,[(false,1/4),(true,3/4)]⟩
private def bindPose (arm : Bool) : Rigid3 :=
  if arm then {position := ⟨2,0,0⟩} else {}
private def raised (arm : Bool) : Rigid3 :=
  if arm then ⟨⟨2,0,0⟩,{q := ⟨1,0,0,1⟩}⟩ else {}

#guard deform? bindPose bindPose vertex == some vertex.rest
#guard deform? bindPose raised vertex == some ⟨9/4,3/4,0⟩
#guard deform? bindPose raised {vertex with weights := [(true,1/2),(false,1/4),(true,1/4)]} ==
  deform? bindPose raised vertex
#guard [[],[(false,-1),(true,2)],[(true,1/2)],[(true,2)]].all fun ws =>
  (deform? bindPose raised {vertex with weights := ws}).isNone

private def trim : Visual Nat (Surface Nat Nat Nat) RGB :=
  ⟨0,⟨1,[(2,⟨3,.linear,0,false⟩)],[(5,.scalar (1/4))]⟩,⟨10,20,30⟩⟩
private def edge : Visual Nat (Surface Nat Nat Nat) RGB := {trim with geometry := 1, color := ⟨13,24,30⟩}
private def matchesTrim (r : Surface.Relation Nat) (v : Visual Nat (Surface Nat Nat Nat) RGB) := r.accepts trim v

#guard matchesTrim .shader edge && matchesTrim (.texture 2) edge && matchesTrim (.parameter 5) edge
#guard matchesTrim (.tintWithin 25) edge && !matchesTrim (.tintWithin 24) edge
#guard !matchesTrim (.texture 0) edge
#guard !matchesTrim (.texture 2) {edge with material.textures := [(2,⟨3,.srgb,0,false⟩)]}
#guard !matchesTrim (.parameter 5) {edge with material.parameters :=
  edge.material.parameters ++ edge.material.parameters}

end GamelibTest.Skinning
