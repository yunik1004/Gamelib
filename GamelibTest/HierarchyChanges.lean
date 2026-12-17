import Gamelib.Presentation.Hierarchy.Changes

open Gamelib Gamelib.AssetPlan

private def frame : Asset Nat Bool := ⟨0,"frame",false⟩
private def lens : Asset Nat Bool := ⟨1,"lens",true⟩
private def old : Hierarchy Nat Nat Bool :=
  Hierarchy.ofBindings [[],[1],[2],[3]] [([3],lens),([],frame),([2],lens),([1],lens)]
private def updated : Hierarchy Nat Nat Bool :=
  Hierarchy.ofBindings [[],[1],[4]] [([],frame),([1],{lens with content := false}),([4],lens)]

#guard old.changes [] updated == []
#guard old.changes [[4],[1],[],[9],[4]] updated == [[4],[1],[4]]
#guard old.changes [[2],[3]] updated == [[2],[3]]
#guard old.removals [[4],[1],[],[9],[4]] == [[3],[2]]
#guard !old.retains [1] {lens with intent := "other"}
#guard !old.retains [4] lens
#guard missed old.retains updated.bindings == [[1],[4]]

example (p : List Nat) : p ∈ old.changes [[],[4],[9]] updated ↔
    p ∈ [[],[4],[9]] ∧ old.source p ≠ updated.source p :=
  old.mem_changes

example : missed old.retains updated.bindings = old.changes [[],[1],[4]] updated :=
  old.missed_eq_changes (by decide)
