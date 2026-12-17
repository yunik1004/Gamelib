import Gamelib.Presentation.Hierarchy.Bindings

open Gamelib Gamelib.AssetPlan

private def frame : Asset Nat Bool := ⟨0,"frame",false⟩
private def patch : Asset Nat Bool := ⟨1,"patch",true⟩
private def bs : List (List Nat × Asset Nat Bool) :=
  [([1,2],patch),([1],frame),([],frame),([0],patch)]
private def paths := bs.map Prod.fst
private def parts := Hierarchy.ofBindings paths bs

#guard parts.bindings == bs
#guard Assembly.issues parts == []
#guard parts.source [1,2] == some patch
#guard parts.source [0] == some patch
#guard parts.source [2] == none
#guard Hierarchy.fitsMount paths [] (some [0,1])
#guard !Hierarchy.fitsMount paths [] (some [1])
#guard Hierarchy.fitsMount paths [1,2] (some [])
#guard !Hierarchy.fitsMount paths [2] none

private def orphan := Hierarchy.ofBindings [[1,2],[]] [([1,2],patch),([],frame)]
#guard orphan.sourceId [1,2] == some 1
#guard orphan.source [1,2] == none
#guard !(Assembly.issues (Hierarchy.ofBindings paths (bs ++ bs))).isEmpty

example (path : List Nat) (asset : Asset Nat Bool) :
    parts.source path = some asset ↔ (path,asset) ∈ bs :=
  Hierarchy.source_ofBindings_iff (paths := paths) (bs := bs)
    ((missingPath?_eq_none paths).mp (by decide)) (by decide) rfl path asset

#guard parts.resolveSources [] == ([],[])
#guard parts.resolveSources [[2],[0],[3],[],[0],[2]] ==
  ([[2],[3],[2]], [([0],patch),([],frame),([0],patch)])
#guard orphan.resolveSources [[1,2],[1]] == ([[1,2],[1]],[])

example : parts.resolveSources paths = ([],bs) :=
  (parts.resolveSources_eq_iff paths bs).mpr ⟨rfl,fun b mem =>
    Hierarchy.source_of_binding (paths := paths) (bs := bs)
      ((missingPath?_eq_none paths).mp (by decide)) (by decide) rfl mem⟩
