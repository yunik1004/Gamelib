import Gamelib.Presentation.Hierarchy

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

private abbrev Binding := List Nat × Asset Nat Bool
private def memory : Assignment.Objective Binding :=
  .shared (fun b => [b.2.id]) (· + 1)

#guard (plan.minimizeTree paths memory).map Prod.snd == some 6
#guard (plan.minimizeTree paths (.additive fun b => b.2.id+1)).map Prod.snd == some 8
#guard (plan.minimizeTree paths memory [] [⟨memory,5⟩]).isNone
#guard (plan.minimizeTree paths memory [] [] (fun _ => false)).isNone
#guard (plan.minimizeTree [[]] memory).map Prod.snd == some 1
#guard (plan.minimizeTree [] memory).isNone
#guard (plan.minimizeTree [[],[0,2]] memory).isNone
#guard (plan.minimizeTree [[],[]] memory).isNone
#guard ({plan with catalog := catalog ++ catalog}.minimizeTree paths memory).isNone

private def single := [[],[0],[0,2]]
private def otherSide := [[],[1],[1,2]]
private def oneLight : Assignment.CountRule Binding :=
  ⟨fun b => b.2.content,⟨1,1,Nat.le_refl _⟩⟩

#guard (plan.minimizeTrees (AssetPlan.pathLayouts [[0,2]] [[1,2]]) memory
  [oneLight] [⟨memory,4⟩]).map Prod.fst == some single

private def independent := (List.range 48).map fun i => [i]

-- Two colors allow every pair of shades, but no triple.
private def distinctShades : AssetPlan Nat (List Nat) Bool := { plan with
  relates := fun p q a b => p.length != 2 || q.length != 2 || a.content != b.content }

private def shades := [[0,2],[1,2],[2,2]]
#guard distinctShades.feasibleLayouts [] shades ==
  (AssetPlan.pathLayouts [] shades).drop 1
#guard distinctShades.feasibleLayouts shades [] == []
#guard distinctShades.feasibleLayouts [[0,2],[1,2]] [[2,2]] ==
  [[[],[0],[0,2],[1],[1,2]]]
#guard ({plan with catalog := catalog.take 1}.feasibleLayouts [] shades) == [[[]]]
#guard ({plan with catalog := catalog ++ catalog}.feasibleLayouts [] []) == []
#guard (plan.feasibleLayouts [] []) == [[[]]]

-- A single available frame cannot fill two optional positions under this rule.
private def oneFrame : AssetPlan Nat (List Nat) Bool := { plan with
  relates := fun p q _ _ => p.isEmpty || q.isEmpty }
example : oneFrame.feasibleLayouts [] independent =
    independent.map (fun p => [[],p]) ++ [[[]]] := by native_decide

#guard (plan.minimizeTrees [] memory).isNone
#guard (plan.minimizeTrees [[],[[],[]],[[],[1,2]]] memory).isNone
#guard (plan.minimizeTrees [paths,single] memory [oneLight] [⟨memory,3⟩]).isNone
#guard (plan.minimizeTrees [paths,[[],[0,2]],[[]],single] memory [oneLight] [⟨memory,4⟩]).any
  fun (ps,parts,cost) => ps == single && cost == 4 && (plan.auditTree ps parts).isEmpty
#guard (plan.minimizeTrees [paths,single,otherSide] memory).map Prod.fst == some single
#guard (plan.minimizeTrees [otherSide,single] memory).map Prod.fst == some otherSide
#guard (plan.minimizeTrees [single,paths] memory [] [] (fun parts =>
  (parts.source [1,2]).isSome)).map Prod.fst == some paths

-- Enumerate both shade choices on each side. Vary the candidate sets,
-- the shared budget, the exact number of light shades and the final check.
private def checkTree (mask budget n : Nat) (force : Bool) :=
  let allowed := fun (side id : Nat) => mask.testBit (2*side+id-1)
  let p : AssetPlan Nat (List Nat) Bool := {
    catalog := catalog
    eligible path a := match path with
      | [side,_] => a.id != 0 && allowed side a.id
      | _ => a.id == 0 }
  let price := fun (r l : Nat) => (if r == 1 then 3 else 0) + (if l == 2 then 1 else 0)
  let cost : Assignment.Objective Binding := .additive fun b =>
    if b.1 == [1,2] && b.2.id == 1 then 3 else if b.1 == [0,2] && b.2.id == 2 then 1 else 0
  let choices : List Nat := [1,2]
  let options := choices.flatMap fun r => choices.filterMap fun l =>
    let load := if r == l then 1+(r+1) else 6
    if allowed 1 r && allowed 0 l && load ≤ budget && [r,l].count 2 == n &&
        (!force || l == 2) then some (r,l,price r l) else none
  let expected := (options.mergeSort (fun a b => a.2.2 ≤ b.2.2)).head?
  let counts : List (Assignment.CountRule Binding) :=
    [⟨fun b => b.2.content,⟨n,n,Nat.le_refl _⟩⟩]
  let limits : List (Assignment.Limit Binding) := [⟨memory,budget⟩]
  let accept := fun (parts : AssetPlan.Hierarchy Nat Nat Bool) =>
    !force || (parts.source [0,2]).any (·.content)
  -- The cost above also measures edits to a dark left and a light right shade.
  let old := imported dark light
  let weight := fun (path : List Nat) => if path == [1,2] then 3 else 1
  match p.minimizeTree paths cost counts limits accept,
      p.rebuildWithin old weight paths counts limits accept with
  | none, none => expected.isNone
  | some (parts,total), some (next,changed,score) =>
    (p.auditTree paths parts).isEmpty && (p.auditTree paths next).isEmpty &&
    changed == old.changes paths next && score == (changed.map weight).sum &&
    expected.any fun (r,l,v) =>
      total == v && score == v && [parts,next].all fun tree =>
        (tree.source [0,2]).map Asset.id == some l && (tree.source [1,2]).map Asset.id == some r
  | _, _ => false

example : ((List.range 16).all fun mask => (List.range 7).all fun budget =>
    (List.range 3).all fun n => [false,true].all (checkTree mask budget n)) = true := by
  native_decide

#guard (plan.rebuildWithin [instanceAt [] frame [⟨0,[0]⟩]] expensive paths).isNone
#guard (plan.rebuildWithin [] expensive [[],[1,2]]).isNone
#guard (plan.rebuildWithin [] expensive [[],[]]).isNone
#guard (plan.rebuildWithin [] expensive paths [oneLight] [⟨memory,6⟩]).map
  Prod.snd == some (paths,16)
#guard (plan.rebuildWithin (imported dark light) expensive paths [] [⟨memory,5⟩]).isNone
#guard (plan.rebuildWithin (imported {dark with intent := "legacy"} light) expensive paths
  [oneLight] [⟨memory,6⟩]).map Prod.snd == some ([[0,2]],2)
#guard (plan.rebuildWithin (imported dark light) expensive paths [] []
  (fun parts => parts.source [1,2] == some dark)).map Prod.snd == some ([[1,2],[0,2]],10)

-- A two-shade layout must change one shade. A single shade can stay,
-- but removing the other also removes its frame.
private def checkEdits (l r x y : Nat) (reverseOrder : Bool) :=
  let old := imported dark dark
  let price := fun (p : List Nat) => if p == [0,2] then l else r
  let remove := fun (p : List Nat) => if p.length == 1 then x else y
  let layouts := if reverseOrder then [single,paths] else [paths,single]
  let change := min l r
  let drop := x + y
  let keepBoth := change < drop || (change == drop && !reverseOrder)
  match plan.rebuildLayouts old price remove layouts with
  | none => false
  | some result =>
    result.total == min change drop && (plan.auditTree result.paths result.parts).isEmpty &&
    result.changed == old.changes result.paths result.parts &&
    if keepBoth then
      result.paths == paths && result.removed.isEmpty && result.changed.length == 1
    else
      result.paths == single && result.removed == [[1],[1,2]] && result.changed.isEmpty

example : ((List.range 4).all fun l => (List.range 4).all fun r =>
    (List.range 4).all fun x => (List.range 4).all fun y =>
      [false,true].all (checkEdits l r x y)) = true := by native_decide

#guard (plan.rebuildLayouts (imported dark dark).reverse expensive (fun _ => 0) [single]).any
  fun result => result.removed == [[1,2],[1]] && result.total == 0
#guard (plan.rebuildLayouts (imported dark dark) expensive (fun _ => 1) [single]
  [oneLight] [⟨memory,4⟩]).any fun result =>
    result.changed == [[0,2]] && result.removed == [[1],[1,2]] && result.total == 4
#guard (plan.rebuildLayouts (imported dark dark) expensive (fun _ => 1) [single]
  [oneLight] [⟨memory,3⟩]).isNone
#guard (plan.rebuildLayouts (imported dark light) expensive expensive [paths] [] []
  (fun _ => false)).isNone
#guard (plan.rebuildLayouts [] expensive expensive []).isNone
#guard (plan.rebuildLayouts [instanceAt [] frame [⟨0,[0]⟩]] expensive expensive [single]).isNone
#guard (plan.rebuildLayouts [] expensive expensive [[[],[0,2]],single]).any fun result =>
  result.paths == single && result.removed.isEmpty && result.changed == single && result.total == 6

end HierarchyTest
