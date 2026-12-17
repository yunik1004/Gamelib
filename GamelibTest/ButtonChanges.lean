import Gamelib.Verification.FlowRoute.Buttons

namespace GamelibTest.ButtonChanges
open Gamelib

-- A hand-written edit can enable an existing button or list it on both sides.
#guard
  let edit : Transitions.ButtonChanges Nat := ⟨[2,1,2],[1,3,3]⟩
  let current := [2,4,1,3,4,2]
  let once := edit.repeatable.apply current
  edit.apply current == [2,4,4,2,2,1,2] &&
    once == [4,4,2,1,2] && edit.repeatable.apply once == once

private def menuKeys : Nat → List String
  | 0 => ["stale","stale"]
  | 1 => ["cancel","old","cancel"]
  | 2 => ["exit"]
  | _ => ["ignored"]

private def edits : List (Nat × Transitions.ButtonChanges String) :=
  [(0,⟨["next"],["stale"]⟩),(2,⟨["back"],["exit"]⟩),(1,⟨["more"],["old"]⟩)]

-- Only the first edit per screen applies in a batch. A later batch can edit it again.
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  letI : Hashable String := ⟨fun _ => 0⟩
  let update : List (Nat × Transitions.ButtonChanges String) :=
    [(1,⟨["save","save"],["more"]⟩),(0,⟨["back"],["next"]⟩),(1,⟨["wrong"],[]⟩)]
  [[],[[]],[edits,[],update],[update,edits],[update,update,edits]].all fun batches =>
    let layout := Transitions.prepareButtonBatches menuKeys batches
    let expected := batches.foldl Transitions.applyButtonChanges menuKeys
    [0,1,2,3].all fun s => layout.lookup s == expected s

private def checkBatchLookups (batches : List (List (Nat × Transitions.ButtonChanges Nat))) :=
  let layout := Transitions.prepareButtonBatches (fun s => [s]) batches
  let expected := [[20001],[20002],[20000],[3]]
  let queries := (List.range 1024).map (· % 4)
  queries.map layout.lookup == (List.replicate 256 expected).flatten

#guard checkBatchLookups ((List.range 20000).map fun i =>
  [(i % 3,Transitions.ButtonChanges.mk [i+3] [i])])

end GamelibTest.ButtonChanges
