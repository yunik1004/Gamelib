import Gamelib.Presentation.Revision.Content
import Gamelib.Presentation.Revision.Fork
import Gamelib.Presentation.Revision.Patch

namespace GamelibTest.PresentationEdits
open Gamelib

private def node (id : Nat) (children : List (Mount Nat Nat)) : Part Nat Nat Nat :=
  ⟨⟨id, "base", id⟩, children⟩

private def dag : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩,⟨2,3⟩], node 2 [⟨1,3⟩], node 3 []]

private def loop : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩], node 2 [⟨1,3⟩], node 3 [⟨1,2⟩]]

private def invalid : Assembly Nat Nat Nat :=
  [node 1 [⟨0,2⟩,⟨0,3⟩], node 2 [], node 2 []]

private def shadow : Assembly Nat Nat Nat :=
  [node 1 [⟨2,3⟩,⟨2,4⟩],node 1 [⟨1,4⟩],node 3 [],node 4 []]

private def sameResult {E V : Type} [DecidableEq E] [DecidableEq V] :
    Except E V → Except E V → Bool
  | .error e, .error f => e == f
  | .ok x, .ok y => x == y
  | _, _ => false

private def wide (n : Nat) : Assembly Nat Nat Nat :=
  (List.range n).map (fun i => node i []) ++
    [node n ((List.range n).map fun i => ⟨i,i⟩)]

private def chainTo (n : Nat) (tail : List (Mount Nat Nat)) : Assembly Nat Nat Nat :=
  (List.range n).map (fun i => node i [⟨0,i+1⟩]) ++ [node n tail]

private def same (n : Nat) (asset : Asset Nat Nat) := asset.content == n

-- Two paths to asset 3 must observe the same edit.
private def bothPaths (direct nested : Nat) : List (MountSpec Nat Nat Nat) :=
  [⟨1,[2],[direct],none⟩,⟨1,[1,1],[nested],none⟩]

#guard [dag,loop,invalid,shadow].all fun parts =>
  let plan := parts.prepareAudit
  (List.range 4).all fun target => (List.range 5).all fun value =>
    let edit := fun i old => if i == target then value else old
    let preview := plan.mapContent edit
    let changed := parts.mapContent edit
    (List.range 5).all fun x => (List.range 5).all fun y =>
      let specs := bothPaths x y ++ [⟨1,[],[x,y],some [1]⟩,⟨1,[9],[],none⟩]
      preview.audit same specs == changed.audit same specs

#guard let plan := dag.prepareAudit
  let preview := plan.mapContent fun i v => if i == 3 then 13 else v
  (preview.audit same (bothPaths 13 13)).isEmpty &&
    (plan.audit same (bothPaths 3 3)).isEmpty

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

-- Copy a shared leaf on the nested path while keeping the direct placement.
private def localChecks : List (MountSpec Nat Nat Nat) :=
  [⟨4,[1,1],[13],none⟩,⟨4,[2],[3],none⟩,⟨1,[1,1],[3],none⟩]

#guard match dag.forkAt same 1 4 [(1,5),(1,6)] (· + 10) localChecks with
  | .ok out =>
    out.map (·.asset.id) == [1,2,3,4,5,6] &&
    out.resolve 4 [1,1] == some ⟨6,"base",13⟩ &&
    out.resolve 4 [2] == dag.resolve 1 [2] &&
    out.resolve 1 [1,1] == dag.resolve 1 [1,1] &&
    (out.applyPatch same (out.partDiff dag) []).toOption == some dag
  | _ => false

#guard match dag.forkAt same 1 4 [] (· + 1) [] with
  | .ok out => out.resolve 4 [] == some ⟨4,"base",2⟩ && out.child 4 1 == some 2
  | _ => false
#guard dag.forkAt same 1 4 [(1,5),(9,6)] id [] matches .error (.unresolved (.missingSlot 2 9))
#guard dag.forkAt same 8 4 [] id [] matches .error (.unresolved (.missingPart 8))
#guard dag.forkAt same 1 4 [(1,3)] id [] matches .error (.rejected [.invalid (.duplicate 3)])
#guard dag.forkAt same 1 4 [(1,4)] id [] matches .error (.rejected (.invalid (.duplicate 4) :: _))
#guard dag.forkAt same 1 4 [(1,5),(1,6)] id localChecks matches
  .error (.rejected [.atPath 4 [1,1] (.rejected 6 13)])
#guard loop.forkAt same 8 4 [] id [] matches .error (.invalidSource [.cycle [2,3,2]])

-- Two slots share a child at each level. Slot 2 is always missing.
private def sharedTree : Assembly Nat Nat Nat :=
  [node 0 [⟨0,1⟩,⟨1,1⟩],node 1 [⟨0,2⟩,⟨1,2⟩],node 2 [⟨0,3⟩,⟨1,3⟩],node 3 []]

private def slotPaths (base : Nat) :=
  (List.range 4).flatMap fun n =>
    (List.range (base^n)).map fun code => (List.range n).map fun k => code / base^k % base

#guard (slotPaths 2).all fun selected =>
  let route := selected.zipIdx 11
  match sharedTree.forkAt same 0 10 route (· + 100) [] with
  | .error _ => false
  | .ok out =>
    out.map (·.asset.id) == [0,1,2,3] ++ (List.range (selected.length+1)).map (· + 10) &&
      (slotPaths 3).all fun path =>
        let original := sharedTree.resolve 0 path
        let expected := if path.isPrefixOf selected then
            some (Asset.mk (10+path.length) "base"
              (if path == selected then 100+path.length else path.length))
          else original
        out.resolve 0 path == original && out.resolve 10 path == expected

-- Include absent roots, missing slots, repeated IDs and failing requirements.
#guard [sharedTree,loop,invalid,shadow].all fun parts =>
  let plan := parts.prepareAudit
  [0,1,9].all fun root => [0,10,11].all fun fresh =>
    (slotPaths 3).all fun path =>
      let route := path.zipIdx 11
      let specs : List (MountSpec Nat Nat Nat) := [⟨fresh,path,[102],none⟩]
      let preview := plan.forkAt same root fresh route (· + 100) specs
      let direct := parts.forkAt same root fresh route (· + 100) specs
      sameResult (preview.map Assembly.AuditPlan.materialize) direct

#guard let plan := dag.prepareAudit
  match plan.forkAt same 1 4 [(1,5),(1,6)] (· + 10) localChecks with
  | .error _ => false
  | .ok next =>
    let undo := plan.ids.map PartEdit.keep
    let changed := next.mapContent fun i v => if i == 3 then 30 else v
    (next.previewPatch same undo (bothPaths 3 3)).toOption.any (fun p => p.materialize == dag) &&
      (changed.previewPatch same undo (bothPaths 3 3)).toOption.isNone &&
      (changed.previewPatch same undo []).toOption.any
        (fun p => p.materialize == dag.editContent 3 (fun _ => 30))

#guard let plan := (chainTo 10000 []).prepareAudit
  let path := List.replicate 10000 0
  match plan.forkAt same 0 10001 (path.zipIdx 10002) (· + 1) [] with
  | .error _ => false
  | .ok next =>
    next.ids.length == 20002 &&
      next.index.resolve 10001 path == some ⟨20001,"base",10001⟩ &&
      next.index.resolve 0 path == some ⟨10000,"base",10000⟩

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

-- Each edit addresses a distinct child through the shared root. Read every
-- result in both orders, then introduce one conflicting direct edit at the end.
#guard Id.run do
  let n := 4096
  let ids := List.range n
  let plan := (wide n).prepareAudit
  let edits : List (ContentEdit Nat Nat Nat) := ids.map fun i => ⟨⟨n,[i]⟩,n+i+1⟩
  let .ok preview := plan.reviseMany same edits [] | return false
  if preview.materialize.map (·.asset.content) != (ids.map (n+·+1)) ++ [n] then return false
  for i in ids.reverse do
    if (preview.index.resolve n [i]).map Asset.content != some (n+i+1) then return false
  let .error issue := plan.reviseMany same (edits ++ [⟨⟨0,[]⟩,0⟩]) [] | return false
  return issue == .conflict 0 ⟨n,[0]⟩ ⟨0,[]⟩

-- Compare first errors and every resulting part, including the untouched root.
#guard [dag,loop,invalid,shadow].all fun parts =>
  let plan := parts.prepareAudit
  let choices : List (ContentEdit Nat Nat Nat) :=
    [[1],[2],[1,1],[9]].flatMap fun path => [3,13].map fun v => ⟨⟨1,path⟩,v⟩
  choices.all fun a => choices.all fun b => choices.all fun c =>
    let specs := bothPaths 13 13
    let preview := plan.reviseMany same [a,b,c] specs
    let direct := parts.reviseMany same [a,b,c] specs
    sameResult (preview.map Assembly.AuditPlan.materialize) direct &&
      sameResult (preview.map fun p => (List.range 5).map p.index.findPart)
        (direct.map fun assembly => (List.range 5).map assembly.findPart)

#guard match dag.prepareAudit.reviseMany same (batch 13 13) (bothPaths 13 13) with
  | .error _ => false
  | .ok first =>
    match first.reviseMany same [⟨⟨1,[2]⟩,3⟩] (bothPaths 3 3) with
    | .error _ => false
    | .ok second =>
      second.materialize == dag.editContent 2 (fun _ => 12) &&
      (second.index.resolve 1 [1]).map Asset.content == some 12 &&
      (first.index.resolve 1 [1,1]).map Asset.content == some 13

-- Materialization preserves list order, even for unvisited or shadowed parts.
#guard [[],dag,invalid,shadow,loop,node 7 [] :: dag].all fun (parts : Assembly Nat Nat Nat) =>
  let plan := parts.prepareAudit
  let first := plan.mapContent fun i n => n + i
  let second := first.mapContent fun _ n => n * 2
  plan.materialize == parts &&
    second.materialize == parts.mapContent (fun i n => (n + i) * 2) &&
    second.errors == parts.issues

#guard let parts : Assembly Nat Nat Nat := node 7 [] :: dag
  match parts.prepareAudit.reviseMany same (batch 13 13) (bothPaths 13 13) with
  | .error _ => false
  | .ok preview => preview.materialize == node 7 [] :: dag.mapContent
      (fun i v => if i == 1 then v else v + 10)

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

end GamelibTest.PresentationEdits
