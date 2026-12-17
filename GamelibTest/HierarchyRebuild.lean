import Gamelib.Presentation.Hierarchy.Rebuild

open Gamelib Gamelib.AssetPlan

private def frame : Asset Nat Bool := ⟨0,"frame",false⟩
private def lens : Asset Nat Bool := ⟨1,"lens",true⟩
private def old : Hierarchy Nat Nat Bool :=
  Hierarchy.ofBindings [[],[1]] [([1],lens),([],frame)]
private def cost (p : List Nat) := if p.isEmpty then 5 else 2
private def remove (p : List Nat) := if p.isEmpty then 7 else 3
private def plan : AssetPlan Nat (List Nat) Bool where
  catalog := [frame,lens]
  eligible p a := a.id == (if p.isEmpty then 0 else 1)

private def target : List (List Nat) := [[2],[]]

#guard (plan.rebuild old cost target).any fun (parts,changed,total) =>
  changed == [[2]] && total == 2 && changed == old.changes target parts &&
    total == (old.changeCost cost).score parts.bindings
#guard (plan.rebuildWithin old cost target).any fun (parts,changed,total) =>
  changed == [[2]] && total == 2 && total == (old.prepareChangeCost cost target).score parts.bindings
#guard (plan.rebuildLayouts old cost remove [target]).any fun r =>
  r.changed == [[2]] && r.removed == [[1]] && r.total == 5 &&
    r.total == (old.prepareEditCost cost remove [target]).score r.parts.bindings
#guard (plan.rebuildLayouts old cost remove [target ++ target]).isNone
