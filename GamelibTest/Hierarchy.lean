import Gamelib.Presentation.Hierarchy.Rebuild

namespace HierarchyTest
open Gamelib

private def catalog : List (Asset Nat Bool) :=
  [⟨0,"frame",false⟩,⟨1,"shade",false⟩,⟨2,"shade",true⟩]

-- Both hands reuse the frame. Their shades must differ.
private def plan : AssetPlan Nat (List Nat) Bool where
  catalog := catalog
  eligible path a := if path.length < 2 then a.id == 0 else a.id != 0
  relates p q a b := p != [0,2] || q != [1,2] || a.content != b.content

private def paths := [[1,2],[0],[1],[],[0,2]]
#guard match plan.assembleTree paths with
  | .built parts =>
    parts.map (·.asset.id) == paths && (Assembly.issues parts).isEmpty &&
    [[],[0],[1]].all (fun p => (parts.source p).map Asset.id == some 0) &&
    (parts.source [1,2]).map Asset.id == some 1 &&
    (parts.source [0,2]).map Asset.id == some 2 &&
    (parts.source [0,2,2]).isNone && (parts.source [2]).isNone
  | _ => false
#guard match plan.assembleTree [[]] with
  | .built parts => parts.length == 1 && (parts.source []).map Asset.id == some 0
  | _ => false
#guard match plan.assembleTree [] with
  | .missingPath [] => true
  | _ => false
#guard match plan.assembleTree [[],[1],[1,2,3]] with
  | .missingPath [1,2] => true
  | _ => false
#guard match plan.assembleTree [[1],[],[1]] with
  | .duplicatePaths => true
  | _ => false
#guard match {plan with catalog := catalog ++ catalog}.assembleTree paths with
  | .duplicateIds => true
  | _ => false
#guard match {plan with catalog := catalog.take 2}.assembleTree paths with
  | .conflict core => core == [[1,2],[0,2]]
  | _ => false

-- Compare all subsets of a depth-two binary tree with the parent rule.
private def nodes := [[],[0],[1],[0,0],[0,1],[1,0],[1,1]]
private def shared : AssetPlan Nat (List Nat) Bool where
  catalog := catalog.take 1
  eligible _ _ := true

private def verify (mask : Nat) : Bool :=
  let ps := (nodes.zipIdx.filter fun x => mask.testBit x.2).map Prod.fst
  let complete := ps.contains [] && ps.all fun p => ps.contains p.dropLast
  match shared.assembleTree ps with
  | .built parts =>
    complete && (Assembly.issues parts).isEmpty && (shared.auditTree ps parts.reverse).isEmpty &&
    nodes.all fun p => (parts.source p).isSome == ps.contains p
  | .missingPath p => !complete && !ps.contains p
  | _ => false

#guard (List.range 128).all verify
#guard match shared.assembleTree ((List.range 33).map (fun n => List.replicate n 0)).reverse with
  | .built parts => (parts.source (List.replicate 32 0)).map Asset.id == some 0 &&
    (Assembly.issues parts).isEmpty
  | _ => false

-- A supplier can list parts in any order or choose different valid shades.
private def instanceAt (path : List Nat) (a : Asset Nat Bool)
    (links : List (Mount Nat (List Nat)) := []) : Part (List Nat) Nat (Asset Nat Bool) :=
  ⟨⟨path,"",a⟩,links⟩

private def frame : Asset Nat Bool := ⟨0,"frame",false⟩
private def dark : Asset Nat Bool := ⟨1,"shade",false⟩
private def light : Asset Nat Bool := ⟨2,"shade",true⟩
private def imported (left right : Asset Nat Bool) : AssetPlan.Hierarchy Nat Nat Bool :=
  [instanceAt [] frame [⟨0,[0]⟩,⟨1,[1]⟩],
   instanceAt [0] frame [⟨2,[0,2]⟩],instanceAt [1] frame [⟨2,[1,2]⟩],
   instanceAt [0,2] left,instanceAt [1,2] right]

#guard plan.auditTree paths (imported dark light) == []
#guard plan.auditTree paths (imported light dark).reverse == []
#guard plan.auditTree paths (imported light light) == [.incompatible [0,2] [1,2]]
#guard plan.auditTree paths (imported frame light) == [.ineligible [0,2] 0]
#guard plan.auditTree paths (imported {dark with content := true} dark) == [.changed [0,2] 1]
#guard plan.auditTree paths (imported {dark with intent := "replacement"} light) ==
  [.changed [0,2] 1]
#guard plan.auditTree paths (imported {dark with id := 8} light) == [.unknown [0,2] 8]
#guard plan.auditTree paths (imported dark light ++ [instanceAt [3] frame]) == [.extra [3]]
#guard plan.auditTree [[],[0]] [instanceAt [] frame,instanceAt [0] frame] == [.missing [0]]
#guard plan.auditTree [[],[0],[1]]
    [instanceAt [] frame [⟨0,[1]⟩,⟨1,[0]⟩],instanceAt [0] frame,instanceAt [1] frame] ==
    [.wrongLink [] 0 [1],.wrongLink [] 1 [0]]
#guard plan.auditTree [[]] [instanceAt [] frame [⟨0,[0]⟩]] == [.invalid (.missing [] 0 [0])]
#guard plan.auditTree [[],[]] [] == [.duplicatePaths]
#guard plan.auditTree [[],[1,2]] [] == [.missingParent [1]]
#guard {plan with catalog := catalog ++ catalog}.auditTree paths [] == [.duplicateIds]

private def expensive (p : List Nat) := if p == [1,2] then 8 else 2

#guard match plan.rebuild (imported dark dark) expensive paths with
  | some (next,ms,n) =>
    ms == [[0,2]] && n == 2 && (plan.auditTree paths next).isEmpty &&
      next.source [0,2] == some light && next.source [1,2] == some dark
  | none => false
#guard match plan.rebuild (imported dark dark) (fun p => 10 - expensive p) paths with
  | some (next,ms,n) =>
    ms == [[1,2]] && n == 2 && next.source [0,2] == some dark && next.source [1,2] == some light
  | none => false
#guard (plan.rebuild (imported dark light) expensive paths).map Prod.snd == some ([],0)
#guard (plan.rebuild (imported dark light) expensive [[]]).map Prod.snd == some ([],0)
#guard (plan.rebuild (imported {dark with intent := "legacy"} light) expensive paths).map
  Prod.snd == some ([[0,2]],2)
#guard (plan.rebuild [] expensive paths).map Prod.snd == some (paths,16)
#guard (plan.rebuild [instanceAt [] frame [⟨0,[0]⟩]] expensive paths).isNone
#guard (plan.rebuild [] expensive [[],[1,2]]).isNone
#guard (plan.rebuild [] expensive [[],[]]).isNone
#guard ({plan with catalog := catalog.take 2}.rebuild [] expensive paths).isNone

-- Compare all four previous shade combinations against both permissible
-- replacements at every pair of integer weights from zero through four.
private def checkCost (l r : Asset Nat Bool) (x y : Nat) : Bool :=
  let old := imported l r
  let price := fun (p : List Nat) => if p == [0,2] then x else y
  let expected := fun a b => (if l == a then 0 else x) + (if r == b then 0 else y)
  match plan.rebuild old price paths with
  | none => false
  | some (next,ms,n) =>
    (plan.auditTree paths next).isEmpty && ms == old.changes paths next &&
      n == min (expected dark light) (expected light dark) && n == (ms.map price).sum

#guard [dark,light].all fun l => [dark,light].all fun r =>
  (List.range 5).all fun x => (List.range 5).all fun y => checkCost l r x y

end HierarchyTest
