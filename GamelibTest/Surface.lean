import Gamelib.Presentation.Surface

namespace GamelibTest.Surface
open Gamelib

private def steel : RGB := ⟨160,180,200⟩
private def normal : Surface.Texture Nat := ⟨12,.data,1,false⟩
private def blade : Visual String (Surface String Nat String) RGB :=
  ⟨"sabre",⟨"metal",[("normal",normal),("base",⟨3,.srgb,0,true⟩)],
    [("rough",.scalar (1/4)),("glow",.toggle false),("edge",.color steel)]⟩,steel⟩
private def rules : List (Surface.Rule String Nat String) :=
  [.shader "metal",.texture "normal" normal,.parameter "glow" (.toggle false),
   .scalar "rough" ⟨1/4,1/2,by decide +kernel⟩,.palette [steel],.parameter "edge" (.color steel)]
private def checkRough (value : Surface.Value) :=
  Surface.issues rules {blade with material.parameters :=
    [("rough",value),("glow",.toggle false),("edge",.color steel)]}

#guard (Surface.issues rules blade).isEmpty
#guard (checkRough (.scalar (1/2))).isEmpty
#guard checkRough (.scalar (3/4)) == [(3,.parameter "rough" [.scalar (3/4)])]
#guard checkRough (.toggle false) == [(3,.parameter "rough" [.toggle false])]
#guard Surface.issues rules {blade with material.textures := []} == [(1,.texture "normal" [])]
#guard Surface.issues rules {blade with material.textures := [("normal",normal),("normal",normal)]}
  == [(1,.texture "normal" [normal,normal])]
#guard [{normal with encoding := .srgb},{normal with uv := 0},{normal with nearest := true},
    {normal with id := 13}].all fun bad =>
  Surface.issues rules {blade with material.textures := [("normal",bad)]} ==
    [(1,.texture "normal" [bad])]
#guard
  let red : RGB := ⟨255,0,0⟩
  Surface.issues (rules ++ [.palette []]) {blade with color := red, material.shader := "cloth"}
    == [(0,.shader "cloth"),(4,.tint red),(6,.tint red)]
#guard Surface.issues rules {blade with material.parameters := ("glow",.toggle true) ::
    blade.material.parameters} == [(2,.parameter "glow" [.toggle true,.toggle false])]

end GamelibTest.Surface
