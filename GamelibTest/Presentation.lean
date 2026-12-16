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

#guard ((dag.lineage 1 [1,1]).map (·.map Asset.id)) == some [1,2,3]
#guard ((dag.lineage 1 [2]).map (·.map Asset.id)) == some [1,3]
#guard ((dag.lineage 1 []).map (·.map Asset.id)) == some [1]
#guard (dag.lineage 1 [1,9]).isNone
#guard (dag.lineage 9 []).isNone
#guard dag.opacityAt (fun _ => 1/2) 1 [1,1] == some (1/8)
#guard dag.opacityAt (fun _ => 1/2) 1 [2] == some (1/4)
#guard dag.opacityAt (fun _ => 0) 1 [1,9] == none
#guard dag.opacityAt (fun part => if part.id == 1 then 0 else 2) 1 [2] == none

-- The shared leaf inherits a different opacity through each parent.
private def checkOpacity (root mid leaf : Rat) :=
  let level := fun p : Asset Nat Nat => if p.id == 1 then root else if p.id == 2 then mid else leaf
  let valid := fun x : Rat => 0 ≤ x && x ≤ 1
  dag.opacityAt level 1 [] == (if valid root then some root else none) &&
  dag.opacityAt level 1 [2] == (if valid root && valid leaf then some (root*leaf) else none) &&
  dag.opacityAt level 1 [1,1] ==
    (if valid root && valid mid && valid leaf then some (root*mid*leaf) else none)

#guard let values : List Rat := [-1/3,0,1/4,1/2,2/3,1,4/3]
  values.all fun x => values.all fun y => values.all (checkOpacity x y)

private def dim (x y z : Rat) (p : Asset Nat Nat) :=
  if p.id == 1 then x else if p.id == 2 then y else z

private def inspect (x y z limit : Rat) :=
  dag.checkOpacity (dim x y z) 1 [1,1] limit

#guard inspect 1 1 1 1 matches .ok 1
#guard inspect 1 1 0 0 matches .ok 0
#guard inspect 0 1 1 1 matches .error (.below 0 1 1 0)
#guard inspect 1 0 0 1 matches .error (.below 1 2 1 0)
#guard inspect 0 1 2 1 matches .error (.invalidFactor 3 2)
#guard inspect 2 3 4 1 matches .error (.invalidFactor 1 2)
#guard dag.checkOpacity (dim 2 0 1) 1 [1,4] 1 matches .error (.missingSlot 2 4)
#guard dag.checkOpacity (dim 1 1 1) 9 [] 0 matches .error (.missingPart 9)
#guard dag.checkOpacity (dim 1 1 1) 9 [] 2 matches .error (.invalidMinimum 2)
#guard (Assembly.checkOpacity [node 1 [⟨2,9⟩]] (dim 1 1 1) 1 [2] 1)
  matches .error (.missingPart 9)

-- Compare each crossing with all three prefix products.
private def crossing (x y z limit : Rat) :=
  let levels := [x,x*y,x*y*z]
  match inspect x y z limit, levels.findIdx? (· < limit) with
  | .ok value, none => value == x*y*z
  | .error (.below depth id prior after), some i =>
    depth == i && id == i+1 && [1,x,x*y][i]? == some prior && levels[i]? == some after
  | _, _ => false

#guard let values : List Rat := [0,1/4,1/3,1/2,2/3,3/4,1]
  values.all fun x => values.all fun y => values.all fun z => values.all (crossing x y z)

private def loop : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩], node 2 [⟨1,3⟩], node 3 [⟨1,2⟩]]
#guard loop.issues == [.cycle [2,3,2]]
private def invalid : Assembly Nat Nat Nat :=
  [node 1 [⟨0,2⟩,⟨0,3⟩], node 2 [], node 2 []]
#guard invalid.issues == [.duplicate 2, .occupied 1 0, .missing 1 0 3]

private def collectId (n : Nat) (asset : Asset Nat Nat) := 10*n + asset.id
#guard (dag.foldPath collectId 0 1 [1,1]).toOption == some (123,node 3 [])
#guard (dag.foldPath collectId 0 1 []).toOption == some (1,node 1 [⟨1,2⟩,⟨2,3⟩])
#guard dag.foldPath collectId 0 1 [1,9,8] matches .error (.missingSlot 2 9)
#guard dag.foldPath collectId 0 9 [1] matches .error (.missingPart 9)
#guard (Assembly.foldPath [node 1 [⟨2,4⟩]] collectId 0 1 [2,7])
  matches .error (.missingPart 4)
#guard invalid.foldPath collectId 0 1 [0] matches .ok (12,_)

-- A bounded path can revisit a part. The separate catalog audit rejects cycles.
#guard (loop.foldPath (fun n _ => n+1) 0 1 (List.replicate 100000 1)).toOption.map Prod.fst ==
  some 100001

private def compareWalk (parts : Assembly Nat Nat Nat) (root : Nat) (path : List Nat) :=
  let visits := (List.range (path.length+1)).mapM fun i => parts.resolve root (path.take i)
  let walk := (parts.foldPath collectId 0 root path).toOption
  parts.lineage root path == visits &&
    walk.map Prod.fst == visits.map (fun chain => chain.foldl collectId 0) &&
    walk.map (fun pair => pair.2.asset) == parts.resolve root path

#guard [dag,loop,invalid].all fun parts => (List.range 5).all fun root =>
  (List.range 5).all fun len => (List.range (3^len)).all fun code =>
    compareWalk parts root ((List.range len).map fun i => code / 3^i % 3)

private def shadow : Assembly Nat Nat Nat :=
  [node 1 [⟨2,3⟩,⟨2,4⟩],node 1 [⟨1,4⟩],node 3 [],node 4 []]
#guard shadow.index.child 1 1 == none
#guard shadow.index.child 1 2 == some 3
#guard shadow.index.foldPath collectId 0 1 [1] matches .error (.missingSlot 1 1)
#guard shadow.index.checkOpacity (dim 1 1 0) 1 [2] 1 matches .error (.below 1 3 1 0)

private def sameResult {E V : Type} [DecidableEq E] [DecidableEq V] :
    Except E V → Except E V → Bool
  | .error e, .error f => e == f
  | .ok x, .ok y => x == y
  | _, _ => false

#guard [dag,loop,invalid,shadow].all fun parts =>
  let index := parts.index
  let level := dim 1 (1/2) (1/3)
  (List.range 5).all fun root =>
    (List.range 5).all fun len => (List.range (3^len)).all fun code =>
      let path := (List.range len).map fun i => code / 3^i % 3
      index.findPart root == parts.findPart root &&
        index.resolve root path == parts.resolve root path &&
        index.lineage root path == parts.lineage root path &&
        index.opacityAt level root path == parts.opacityAt level root path &&
        sameResult (index.foldPath collectId 0 root path) (parts.foldPath collectId 0 root path) &&
        sameResult (index.checkOpacity level root path (1/4))
          (parts.checkOpacity level root path (1/4))

private def wide (n : Nat) : Assembly Nat Nat Nat :=
  (List.range n).map (fun i => node i []) ++
    [node n ((List.range n).map fun i => ⟨i,i⟩)]

-- Four edges, each with three possible nodes and one missing target.
-- Vary root order, duplicate slots, repeated IDs and shadowed children.
private def issueSample (n : Nat) : Assembly Nat Nat Nat :=
  let child := fun k => n / 4^k % 4
  let root := node 0 [⟨0,child 0⟩,⟨if n.testBit 8 then 0 else 1,child 1⟩]
  let mid := node 1 [⟨0,child 2⟩]
  let last := node (if n.testBit 9 then 1 else 2) [⟨0,child 3⟩]
  let parts := [root,mid,last] ++ if n.testBit 10 then [node 0 [],node 1 []] else []
  if n.testBit 11 then parts.reverse else parts

#guard (List.range 4096).all fun n =>
  let parts := issueSample n
  parts.issuesIndexed == parts.issues

-- A long prefix must not appear in the reported cycle.
private def chainTo (n : Nat) (tail : List (Mount Nat Nat)) : Assembly Nat Nat Nat :=
  (List.range n).map (fun i => node i [⟨0,i+1⟩]) ++ [node n tail]

#guard (chainTo 10000 []).issuesIndexed.isEmpty
#guard (chainTo 10000 [⟨0,9998⟩]).issuesIndexed == [.cycle [9998,9999,10000,9998]]

-- Finish the deep branch before visiting the root's second slot.
#guard let root := node 10001 [⟨0,0⟩,⟨1,10001⟩]
  let parts : Assembly Nat Nat Nat := root :: chainTo 10000 []
  parts.issuesIndexed == [.cycle [10001,10001]]

-- The second branch reuses a completed descendant before closing a cycle at the root.
#guard let branch : Assembly Nat Nat Nat :=
    [node 0 [⟨0,1⟩,⟨1,2⟩],node 1 [⟨0,3⟩],node 2 [⟨0,3⟩,⟨1,0⟩],node 3 []]
  branch.issuesIndexed == [.cycle [0,2,0]]

#guard (wide 10000).prepareAudit.errors.isEmpty

#guard let index := (wide 10000).index
  (List.range 10000).all fun i =>
    let preview := index.mapContent fun key v => if key == i then v+1 else v
    (index.resolve 10000 [i]).map Asset.id == some i &&
      (preview.resolve 10000 [i]).map Asset.content == some (i+1)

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

private def diffSample (n : Nat) : Assembly Nat Nat Nat :=
  let parts := (layout n).mapContent fun i v => if n.testBit i then v+1 else v
  if n.testBit 4 then node 2 [] :: parts else parts

#guard let samples := (List.range 64).map fun n =>
    let parts := diffSample n
    (parts,parts.prepareAudit)
  samples.all fun (src,before) => samples.all fun (dst,after) =>
    let expected := src.contentDiff dst
    src.contentDiffIndexed dst == expected && before.contentDiff after == expected

#guard let parts := wide 10000
  let changed := parts.mapContent fun i v => if i % 2 == 0 then v+1 else v
  parts.contentDiffIndexed changed ==
    (List.range 5001).map fun i => ⟨⟨2*i,[]⟩,2*i+1⟩

#guard let plan := dag.prepareAudit
  match plan.reviseMany same (batch 13 13) (bothPaths 13 13) with
  | .error _ => false
  | .ok preview =>
    let undo := preview.contentDiff plan
    undo == [⟨⟨2,[]⟩,2⟩,⟨⟨3,[]⟩,3⟩] &&
      (preview.reviseMany same undo (bothPaths 3 3)).toOption.any
        (fun restored => restored.materialize == dag) &&
      (preview.reviseMany same undo (bothPaths 13 13)).toOption.isNone

private def patchCheck (i j : Nat) :=
  let src := layout i
  let dst := layout j
  let patch := src.partDiff dst
  let changed := dst.countP fun p => !(src.any fun q => q.asset == p.asset)
  let plan := src.prepareAudit
  let roundTrip := (plan.previewPatch same patch []).toOption.any fun preview =>
    preview.materialize == dst &&
      (preview.previewPatch same (preview.index.partDiff src) []).toOption.any
        (fun restored => restored.materialize == src)
  roundTrip && plan.index.partDiff dst == patch &&
    (plan.applyPatch same patch []).toOption == some dst &&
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

-- Stale entries precede invalid sources. A new graph needs a fresh audit.
#guard [dag,shadow,invalid,loop,rewired].all fun base =>
  let prior := base.index
  [dag,shadow,invalid,loop,rewired].all fun current =>
    let plan := current.prepareAudit
    let specs := bothPaths 3 3
    [delta,[],[.keep 42],[.keep 3,.keep 3],[.keep 2],
      [.relink 1 [⟨1,1⟩]],[.keep 1,.keep 3,.keep 1]].all fun patch =>
        sameResult ((plan.previewPatch same patch specs).map Assembly.AuditPlan.materialize)
          (current.applyPatch same patch specs) &&
          sameResult ((plan.previewPatchFrom same prior patch specs).map Assembly.AuditPlan.materialize)
            (current.applyPatchFrom same base patch specs) &&
          sameResult (plan.applyPatch same patch specs) (current.applyPatch same patch specs) &&
          sameResult (plan.applyPatchFrom same prior patch specs)
            (current.applyPatchFrom same base patch specs)

#guard let base := wide 10000
  let plan := base.prepareAudit
  let edits := plan.index.partDiff base.reverse
  edits == (List.range 10001).reverse.map PartEdit.keep &&
    (plan.previewPatch same edits [⟨10000,[9999],[9999],none⟩]).toOption.any fun next =>
      next.materialize == base.reverse && next.index.child 10000 9999 == some 9999

-- A payload edit after a relink uses the new path. Restoration checks can reject the old layout.
#guard match dag.prepareAudit.previewPatch same delta [] with
  | .error _ => false
  | .ok preview =>
    let checks : List (MountSpec Nat Nat Nat) := [⟨1,[3],[14],none⟩]
    (preview.index.resolve 1 [1]).isNone &&
      (preview.previewPatch same (preview.index.partDiff dag) checks).toOption.isNone &&
      (preview.reviseMany same [⟨⟨1,[3]⟩,14⟩] checks).toOption.any fun next =>
        next.materialize == revised.editContent 4 (fun _ => 14)

-- Compare the dependency check with actually reconstructing the target.
private def replayCheck (i j k : Nat) :=
  let base := layout i
  let target := layout j
  let current := layout k
  let edits := base.partDiff target
  let compatible := (current.applyPatch same edits []).toOption == some target
  let plan := current.prepareAudit
  let prior := base.index
  plan.index.patchConflicts prior edits == current.patchConflicts base edits &&
    sameResult ((plan.previewPatchFrom same prior edits []).map Assembly.AuditPlan.materialize)
      (current.applyPatchFrom same base edits []) &&
    sameResult (plan.applyPatchFrom same prior edits []) (current.applyPatchFrom same base edits []) &&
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
