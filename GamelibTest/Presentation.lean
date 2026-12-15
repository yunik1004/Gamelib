import Gamelib.Presentation.Revision
import Gamelib.Presentation.Assembly
import Gamelib.Presentation.Sequence

namespace GamelibTest.Presentation
open Gamelib

private def node (id : Nat) (children : List (Mount Nat Nat)) : Part Nat Nat Nat :=
  ⟨⟨id, "base", id⟩, children⟩

private def dag : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩,⟨2,3⟩], node 2 [⟨1,3⟩], node 3 []]
#guard dag.issues.isEmpty
#guard dag.needs 1 [1,1] (· == 3)
#guard (dag.resolve 1 [3]).isNone

private def loop : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩], node 2 [⟨1,3⟩], node 3 [⟨1,2⟩]]
#guard loop.issues == [.cycle [2,3,2]]
private def invalid : Assembly Nat Nat Nat :=
  [node 1 [⟨0,2⟩,⟨0,3⟩], node 2 [], node 2 []]
#guard invalid.issues == [.duplicate 2, .occupied 1 0, .missing 1 0 3]

private def art : Asset Nat RGB := ⟨1,"base",⟨0,1,2⟩⟩
#guard (art.variant 2 (fun c => {c with red := 3})).content == ⟨3,1,2⟩
#guard art.content.red == 0

private def sequence : Sequence Nat Nat := ⟨[(1,2),(2,0)],3⟩
private def cues := sequence.fromTime 5
#guard cues.map Timed.atTime == [5,7,7]
#guard (cues.expand (fun v => [⟨3-v,v⟩])).map Timed.event == [1,3,2]

private def mounts : List (MountPath Nat Nat) :=
  [⟨1,[1,1]⟩,⟨1,[2]⟩,⟨1,[1,1]⟩,⟨1,[9]⟩]
private def single : MountQuota Nat Nat Nat :=
  { paths := mounts, rules := [3], count := ⟨1,1,by decide⟩ }
private def same (n : Nat) (asset : Asset Nat Nat) := asset.content == n
-- Two paths to asset 3 must observe the same edit.
private def bothPaths (direct nested : Nat) : List (MountSpec Nat Nat Nat) :=
  [⟨1,[2],[direct],none⟩,⟨1,[1,1],[nested],none⟩]

#guard match dag.reviseAt same 1 [2] (· + 10) (bothPaths 13 13) with
  | .ok changed =>
    changed.resolve 1 [2] == some ⟨3,"base",13⟩ &&
    changed.resolve 1 [1,1] == some ⟨3,"base",13⟩ &&
    changed.resolve 1 [1] == dag.resolve 1 [1] &&
    changed.issues.isEmpty
  | .error _ => false
#guard match dag.reviseAt same 1 [1,1] (· + 10) (bothPaths 3 13) with
  | .error errors => errors == [.atPath 1 [2] (.rejected 3 3)]
  | _ => false
#guard match dag.reviseAt same 1 [1,9] id [] with
  | .error errors => errors == [.atPath 1 [1,9] (.missingSlot 2 9)]
  | _ => false
#guard match dag.reviseAt same 1 [] (· + 10) [] with
  | .ok changed => changed.resolve 1 [] == some ⟨1,"base",11⟩
  | _ => false
#guard match loop.reviseAt same 1 [] id [] with
  | .error errors => errors == [.invalid (.cycle [2,3,2])]
  | _ => false
#guard match invalid.reviseAt same 9 [] id [] with
  | .error errors => errors == invalid.issues.map MountIssue.invalid
  | _ => false
#guard (invalid.mapContent (fun _ _ => 0)).issues == invalid.issues
#guard (loop.mapContent (fun _ _ => 0)).issues == loop.issues

private def batch (x y : Nat) : List (ContentEdit Nat Nat Nat) :=
  [⟨⟨1,[1]⟩,12⟩,⟨⟨1,[2]⟩,x⟩,⟨⟨1,[1,1]⟩,y⟩]

#guard match dag.reviseMany same (batch 13 13) (bothPaths 13 13) with
  | .ok changed => changed.resolve 1 [1] == some ⟨2,"base",12⟩ &&
      changed.resolve 1 [1,1] == some ⟨3,"base",13⟩ &&
      changed.resolve 1 [] == dag.resolve 1 []
  | _ => false
#guard match dag.reviseMany same (batch 13 14) [] with
  | .error e => e == .conflict 3 ⟨1,[2]⟩ ⟨1,[1,1]⟩
  | _ => false
#guard match dag.reviseMany same (batch 13 14).reverse [] with
  | .error e => e == .conflict 3 ⟨1,[1,1]⟩ ⟨1,[2]⟩
  | _ => false
#guard match dag.reviseMany same (batch 13 13) (bothPaths 13 3) with
  | .error e => e == .rejected [.atPath 1 [1,1] (.rejected 3 3)]
  | _ => false
#guard match dag.reviseMany same [⟨⟨1,[9]⟩,21⟩] [] with
  | .error e => e == .unresolved ⟨1,[9]⟩
  | _ => false
#guard match invalid.reviseMany same [⟨⟨1,[9]⟩,21⟩] [] with
  | .error e => e == .invalid invalid.issues
  | _ => false
#guard match dag.reviseMany same [] (bothPaths 3 3) with
  | .ok changed => changed.resolve 1 [2] == dag.resolve 1 [2]
  | _ => false

-- Enumerate three replacements across two IDs, one reachable by two paths.
private def checkBatch (code : Nat) :=
  let paths : List (MountPath Nat Nat) := [⟨1,[1]⟩,⟨1,[2]⟩,⟨1,[1,1]⟩]
  let edits := (List.range 3).map fun i =>
    let digit := code / 9^i % 9
    ContentEdit.mk (paths[digit%3]'(by change digit % 3 < 3; omega)) (digit/3)
  let values := fun group => edits.filterMap fun e =>
    if (e.target.path == [1]) == group then some e.value else none
  let consistent := [true,false].all fun group => (values group).eraseDups.length ≤ 1
  let expected := fun id => if id == 1 then 1 else (values (id == 2)).headD id
  let snapshot := fun (parts : Assembly Nat Nat Nat) =>
    parts.map fun p => (p.asset.id,p.asset.content)
  [edits,edits.reverse,edits ++ edits].all fun changes =>
    match dag.reviseMany same changes [] with
    | .error (.conflict ..) => !consistent
    | .ok updated =>
      let forward := dag.contentDiff updated
      let undo := updated.contentDiff dag
      let changed := [2,3].filter fun id => expected id != id
      consistent && forward == changed.map (fun id => ⟨⟨id,[]⟩,expected id⟩) &&
        undo == changed.map (fun id => ⟨⟨id,[]⟩,id⟩) &&
        (dag.reviseMany same forward []).toOption.any (fun replay =>
          snapshot replay == snapshot updated) &&
        (updated.reviseMany same undo []).toOption.any (fun original =>
          snapshot original == snapshot dag) &&
        snapshot updated == [1,2,3].map (fun i => (i,expected i)) &&
      (updated.reviseMany same changes []).toOption.any fun again =>
        snapshot again == snapshot updated
    | _ => false

example : (List.range 729).all checkBatch = true := by native_decide

#guard dag.contentDiff dag == []
#guard dag.contentDiff [node 4 []] == []
#guard match dag.reviseMany same (batch 13 13) [] with
  | .ok updated =>
    updated.contentDiff dag == [⟨⟨2,[]⟩,2⟩,⟨⟨3,[]⟩,3⟩] &&
      (updated.reviseMany same (updated.contentDiff dag) (bothPaths 13 13)).toOption.isNone
  | _ => false

private def revised : Assembly Nat Nat Nat :=
  [node 3 [],node 1 [⟨2,3⟩,⟨3,4⟩],node 4 []]
#guard dag.partDiff revised ==
  [.keep 3,.relink 1 [⟨2,3⟩,⟨3,4⟩],.put (node 4 [])]
private def patchError (result : Except (PatchIssue Nat Nat Nat) (Assembly Nat Nat Nat)) :=
  match result with
  | .error e => some e
  | .ok _ => none

#guard (dag.applyPatch same (dag.partDiff revised) []).toOption == some revised
#guard (revised.applyPatch same (revised.partDiff dag) []).toOption == some dag
#guard patchError (dag.applyPatch same [.keep 4] []) == some (.missingSource 4)
#guard patchError (dag.applyPatch same [.keep 3,.keep 3] []) ==
  some (.rejected [.invalid (.duplicate 3)])
#guard patchError (dag.applyPatch same [.keep 2] []) ==
  some (.rejected [.invalid (.missing 2 1 3)])
#guard patchError (dag.applyPatch same (dag.partDiff loop) []) ==
  some (.rejected [.invalid (.cycle [2,3,2])])
#guard patchError (loop.applyPatch same [] []) == some (.invalidSource [.cycle [2,3,2]])
#guard (dag.applyPatch same [] []).toOption == some []
#guard patchError (dag.applyPatch same [] (bothPaths 3 3)) ==
  some (.rejected [.atPath 1 [2] (.missingPart 1),.atPath 1 [1,1] (.missingPart 1)])

private def layout (n : Nat) : Assembly Nat Nat Nat :=
  let root := node 1 ((if n.testBit 0 then [⟨1,2⟩] else []) ++
    (if n.testBit 1 then [⟨2,3⟩] else []))
  let mid := node 2 (if n.testBit 2 then [⟨1,3⟩] else [])
  let leaf := node 3 []
  let leaf := if n.testBit 3 then {leaf with asset := {leaf.asset with intent := "new"}} else leaf
  let parts := [root,mid,leaf] ++ if n.testBit 4 then [node 4 []] else []
  if n.testBit 5 then parts.reverse else parts

private def patchCheck (i j : Nat) :=
  let src := layout i
  let dst := layout j
  let patch := src.partDiff dst
  let changed := dst.countP fun p => !(src.any fun q => q.asset == p.asset)
  (src.applyPatch same patch []).toOption == some dst && Assembly.payloadCount patch == changed

example : ((List.range 64).all fun i => (List.range 64).all (patchCheck i)) = true :=
  by native_decide

private def delta := dag.partDiff revised
private def rewired : Assembly Nat Nat Nat := [node 1 [],node 3 []]
#guard rewired.patchConflicts dag delta == []
#guard (rewired.applyPatchFrom same dag delta []).toOption == some revised
#guard (dag.editContent 2 (· + 1)).patchConflicts dag delta == []
#guard (dag.editContent 3 (· + 1)).patchConflicts dag delta == [.keep 3]
#guard (dag.editContent 1 (· + 1)).patchConflicts dag delta ==
  [.relink 1 [⟨2,3⟩,⟨3,4⟩]]
#guard match (dag.mapContent fun _ x => x+1).applyPatchFrom same dag delta [] with
  | .error (.stale entries) => entries == delta.take 2
  | _ => false
#guard match rewired.applyPatchFrom same dag [.keep 2] [] with
  | .error (.stale [.keep 2]) => true
  | _ => false
#guard match rewired.applyPatchFrom same dag [.keep 42] [] with
  | .error (.failed (.missingSource 42)) => true
  | _ => false
#guard match loop.applyPatchFrom same dag [] [] with
  | .error (.failed (.invalidSource _)) => true
  | _ => false

-- Compare the dependency check with actually reconstructing the target.
private def replayCheck (i j k : Nat) :=
  let base := layout i
  let target := layout j
  let current := layout k
  let edits := base.partDiff target
  let compatible := (current.applyPatch same edits []).toOption == some target
  (current.patchConflicts base edits).isEmpty == compatible &&
    (current.applyPatchFrom same base edits []).toOption ==
      (if compatible then some target else none)

example : ((List.range 16).all fun i => (List.range 16).all fun j =>
    (List.range 64).all (replayCheck i j)) = true := by native_decide

private def uniform (variant slot : Nat) : MountSpec Nat Nat Nat :=
  if slot == 0 then ⟨1,[],[1],none⟩ else ⟨1,[slot],[variant],none⟩

#guard dag.matchVariants same [2,3] uniform [0,1,2] == .conflict [1,2]
#guard dag.matchVariants same [2,3,2] uniform [1] == .matches [2,2]
#guard dag.matchVariants same [3,2] uniform [] == .matches [3,2]
#guard dag.matchVariants same [] uniform [] == .noVariants
#guard dag.matchVariants same [2,3] uniform [9] == .conflict [9]
#guard invalid.matchVariants same [] uniform [] == .invalid invalid.issues

-- Each bit selects one allowed (variant, requirement) pair.
private def variantCheck (mask : Nat) :=
  let ids := [0,1,2]
  let allowed := fun v a => mask.testBit (3*v+a)
  let spec := fun v a => MountSpec.mk 1 ([] : List Nat) [if allowed v a then 1 else 0] none
  let viable := fun (items : List Nat) => ids.filter fun v => items.all (allowed v)
  match dag.matchVariants same ids spec ids with
  | .matches vs => !vs.isEmpty && vs == viable ids
  | .conflict core => (viable core).isEmpty && !core.isEmpty &&
      core.all fun a => !(viable (core.erase a)).isEmpty
  | _ => false

example : (List.range 512).all variantCheck = true := by native_decide

private def prefer := dag.preferVariants same [2,3] uniform
#guard prefer [0] [1,2] (fun _ a => a) ==
  .matches [⟨3,[(1,[.atPath 1 [1] (.rejected 2 3)])],1⟩]
#guard prefer [1,2] [] (fun _ _ => 0) == .conflict [1,2]
#guard prefer [1] [2,2] (fun _ _ => 3) ==
  .matches [⟨2,List.replicate 2 (2,[.atPath 1 [2] (.rejected 3 2)]),6⟩]
#guard invalid.preferVariants same [2] uniform [] [] (fun _ _ => 0) == .invalid invalid.issues
#guard dag.preferVariants same [] uniform [] [] (fun _ _ => 0) == .noVariants
#guard dag.preferVariants same [3] (fun v a => {uniform v a with rules := [4,5]})
    [] [1] (fun _ _ => 7) ==
  .matches [⟨3,[(1,[.atPath 1 [1] (.rejected 2 4),.atPath 1 [1] (.rejected 2 5)])],7⟩]

private def checkPrices (mask requiredMask : Nat) :=
  let ids := [0,1,2]
  let allowed := fun v a => mask.testBit (3*v+a)
  let spec := fun v a => MountSpec.mk 1 ([] : List Nat) [if allowed v a then 1 else 0] none
  let hard := ids.filter requiredMask.testBit
  let prefs := ids.filter fun a => !requiredMask.testBit a
  let eligible := ids.filter fun v => hard.all (allowed v)
  let price := fun v a : Nat => (v+2*a)%4
  let misses := fun v => prefs.filter fun a => !allowed v a
  let cost := fun v => ((misses v).map (price v)).sum
  let best := eligible.filter fun v => eligible.all fun u => cost v ≤ cost u
  match dag.preferVariants same ids spec hard prefs price with
  | .matches rows => rows.map Assembly.VariantReport.variant == best && rows.all fun r =>
      r.cost == cost r.variant && r.misses.map Prod.fst == misses r.variant
  | .conflict _ => eligible.isEmpty
  | _ => false

example : ((List.range 512).all fun mask => (List.range 8).all (checkPrices mask)) = true :=
  by native_decide

private def shared := {single with unit := MountUnit.asset}

#guard dag.mountCount same single == 2
#guard dag.mountCount same shared == 1
#guard dag.auditQuotas same [shared,single] ==
  [.count 1 2 [(⟨1,[1,1]⟩,3),(⟨1,[2]⟩,3)]]
#guard dag.auditQuotas same [{single with paths := [], count := ⟨0,0,by decide⟩}] == []
#guard dag.auditQuotas same [{single with paths := [⟨1,[9]⟩]}, {single with paths := []}] ==
  [.count 0 0 [],.count 1 0 []]
#guard dag.auditQuotas same [{single with paths := [⟨1,[]⟩], rules := []}] == []
#guard loop.auditQuotas same [single] == [.invalid (.cycle [2,3,2])]
#guard invalid.auditQuotas same [] ==
  [.invalid (.duplicate 2),.invalid (.occupied 1 0),.invalid (.missing 1 0 3)]

-- Each asset satisfies one rule. Neither satisfies both.
#guard dag.auditQuotas same [{single with paths := [⟨1,[1]⟩,⟨1,[2]⟩], rules := [2,3]}] ==
  [.count 0 0 []]

-- Count the shared ID once, retain both paths, and explain the missing slot.
#guard (dag.explainQuota same shared).toOption == some
  ⟨1,0,0,[(⟨1,[1,1]⟩,3),(⟨1,[2]⟩,3)],[.atPath 1 [9] (.missingSlot 1 9)]⟩
#guard (dag.explainQuota same single).toOption.any fun r =>
  r.actual == 2 && r.shortage == 0 && r.excess == 1
#guard (dag.explainQuota same {single with
    paths := [⟨1,[1]⟩,⟨1,[1]⟩,⟨1,[1,9]⟩,⟨8,[]⟩]
    rules := [1,3]
    count := ⟨2,3,by decide⟩}).toOption == some
  ⟨0,2,0,[],[.atPath 1 [1] (.rejected 2 1),.atPath 1 [1] (.rejected 2 3),
    .atPath 1 [1,9] (.missingSlot 2 9),.atPath 8 [] (.missingPart 8)]⟩
#guard match invalid.explainQuota same single with
  | .error errors => errors == invalid.issues
  | _ => false
#guard match loop.explainQuota same shared with
  | .error errors => errors == [.cycle [2,3,2]]
  | _ => false

-- Each slot is empty or refers to one of three shared assets.
private def compareCounts (code mask : Nat) :=
  let slots := [0,1,2]
  let choice := fun (slot : Nat) => code / 4^slot % 4
  let children := (slots.filter (fun slot => choice slot != 0)).map fun slot =>
    Mount.mk slot (choice slot)
  let parts : Assembly Nat Nat Nat := [node 0 children,node 1 [],node 2 [],node 3 []]
  let matchesId := fun (id : Nat) => id != 0 && mask.testBit (id-1)
  let accept := fun (_ : Nat) (a : Asset Nat Nat) => matchesId a.id
  let paths := slots.map fun slot => MountPath.mk 0 [slot]
  let q := {single with paths := paths ++ paths}
  let positions := slots.countP fun slot => matchesId (choice slot)
  let ids := [1,2,3].countP fun id => matchesId id && slots.any (fun slot => choice slot == id)
  let reasons : List (MountIssue Nat Nat Nat) := slots.filterMap fun slot =>
    let id := choice slot
    if id == 0 then some (.atPath 0 [slot] (.missingSlot 0 slot))
    else if matchesId id then none else some (.atPath 0 [slot] (.rejected id 3))
  let correct := fun (unit : MountUnit) (n : Nat) =>
    (parts.explainQuota accept {q with unit}).toOption.any fun r =>
      r.actual == n && r.shortage == 1-n && r.excess == n-1 && r.misses == reasons &&
      r.hits.length == positions
  correct .path positions && correct .asset ids &&
    parts.mountCountBy accept (fun _ => 0) q == positions &&
    parts.mountCountBy accept (fun _ => 0) {q with unit := .asset} == min 1 positions &&
    parts.mountCountBy accept id {q with unit := .asset} == ids &&
    parts.mountCount accept q == positions &&
    parts.mountCount accept {q with unit := .asset} == ids &&
    (parts.auditQuotas accept [q]).isEmpty == (positions == 1)

#guard (List.range 64).all fun code => (List.range 8).all (compareCounts code)

private def group : MountGroup Nat Nat Nat :=
  ⟨{single with paths := [⟨1,[1]⟩,⟨1,[2]⟩],rules := [2]},
   [⟨[],[2],some [1]⟩,⟨[1],[3],some []⟩]⟩

#guard dag.auditGroups same [group] == []
#guard dag.auditGroups same [{group with each := []}] == []
#guard loop.auditGroups same [group] == [.invalid (.cycle [2,3,2])]
#guard invalid.auditGroups same [] == invalid.issues.map MountGroupIssue.invalid
#guard dag.auditGroups same [group,{group with quota := shared}] ==
  [.detail 1 ⟨1,[1,1]⟩ 3 [] (.rejected 3 2),.detail 1 ⟨1,[1,1]⟩ 3 [1] (.missingSlot 3 1),
   .detail 1 ⟨1,[2]⟩ 3 [] (.rejected 3 2),.detail 1 ⟨1,[2]⟩ 3 [1] (.missingSlot 3 1)]
#guard dag.auditGroups same [{group with quota := single,each := [⟨[1],[],none⟩]}] ==
  [.count 0 2 [(⟨1,[1,1]⟩,3),(⟨1,[2]⟩,3)],
   .detail 0 ⟨1,[1,1]⟩ 3 [1] (.missingSlot 3 1),.detail 0 ⟨1,[2]⟩ 3 [1] (.missingSlot 3 1)]
#guard dag.auditGroups same [{group with each := [⟨[],[],some []⟩]}] ==
  [.detail 0 ⟨1,[1]⟩ 2 [] (.unexpected 2 1 3)]
#guard dag.auditGroups same [{group with quota := {single with rules := [9]}}] == [.count 0 0 []]

-- Compare relative checks with full paths over every assignment to three slots.
private def compareDetails (code mask : Nat) :=
  let slots := [0,1,2]
  let choice := fun (s : Nat) => code / 4^s % 4
  let children := (slots.filter fun s => choice s != 0).map fun s => Mount.mk s (choice s)
  let parts : Assembly Nat Nat Nat :=
    [node 0 children,node 1 [⟨0,4⟩],node 2 [⟨0,5⟩],node 3 [],node 4 [],node 5 []]
  let accept := fun (rule : Nat) (a : Asset Nat Nat) =>
    if rule == 0 then mask.testBit (a.id-1) else a.id == rule
  let paths := slots.map fun s => MountPath.mk 0 [s]
  let quota := {single with paths := paths ++ paths, rules := [0], count := ⟨0,3,by decide⟩}
  let specs : List (MountSpec Nat Nat Nat) :=
    (slots.filter fun s => choice s != 0 && mask.testBit (choice s-1)).map
      fun s => ⟨0,[s,0],[4],some []⟩
  let errors := parts.auditGroups accept [⟨quota,[⟨[0],[4],some []⟩]⟩]
  (errors.map fun e => match e with
    | .detail _ a _ path failure => MountIssue.atPath a.root (a.path ++ path) failure
    | _ => .invalid (.duplicate 0)) == parts.audit accept specs

#guard (List.range 64).all fun code => (List.range 8).all (compareDetails code)

end GamelibTest.Presentation
