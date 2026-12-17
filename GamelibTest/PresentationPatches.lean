import Gamelib.Presentation.Revision.Content
import Gamelib.Presentation.Revision.Patch

namespace GamelibTest.PresentationPatches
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

private def same (n : Nat) (asset : Asset Nat Nat) := asset.content == n

-- Two paths to asset 3 must observe the same edit.
private def bothPaths (direct nested : Nat) : List (MountSpec Nat Nat Nat) :=
  [⟨1,[2],[direct],none⟩,⟨1,[1,1],[nested],none⟩]

private def batch (x y : Nat) : List (ContentEdit Nat Nat Nat) :=
  [⟨⟨1,[1]⟩,12⟩,⟨⟨1,[2]⟩,x⟩,⟨⟨1,[1,1]⟩,y⟩]

private def revised : Assembly Nat Nat Nat :=
  [node 3 [],node 1 [⟨2,3⟩,⟨3,4⟩],node 4 []]
#guard dag.partDiff revised ==
  [.keep 3,.relink 1 [⟨2,3⟩,⟨3,4⟩],.put (node 4 [])]
private def patchError (result : Except (PatchIssue Nat Nat Nat) (Assembly Nat Nat Nat)) :=
  match result with
  | .error e => some e
  | .ok _ => none

#guard (dag.applyPatch same [.keep 3,.keep 2] []).toOption == some [node 3 [],node 2 [⟨1,3⟩]]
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

end GamelibTest.PresentationPatches
