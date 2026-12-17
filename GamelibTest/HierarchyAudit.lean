import Gamelib.Presentation.Hierarchy.Audit

open Gamelib Gamelib.AssetPlan

private def frame : Asset Nat Bool := ⟨0,"frame",false⟩
private def lens : Asset Nat Bool := ⟨1,"lens",true⟩
private def plan : AssetPlan Nat (List Nat) Bool where
  catalog := [frame,lens]
  eligible path asset := asset.id == (if path.isEmpty then 0 else 1)

private def paths : List (List Nat) := [[],[1]]
private def received (a : Asset Nat Bool) :=
  Hierarchy.ofBindings paths [([1],a),([],frame)]

#guard plan.auditTree paths (received lens) == []
#guard plan.auditTree paths (received {lens with content := false}) == [.changed [1] 1]
#guard plan.auditTree paths (received {lens with id := 2}) == [.unknown [1] 2]
#guard plan.auditTree paths (received frame) == [.ineligible [1] 0]
#guard plan.auditTree (paths ++ [[]]) (received lens) == [.duplicatePaths]
#guard plan.auditTree paths (Hierarchy.ofBindings [[]] [([],frame)]) == [.missing [1]]

private def rejectPairs := {plan with relates := fun _ _ _ _ => false}
private def mixed := Hierarchy.ofBindings [[],[1],[2]]
  [([1],frame),([],frame),([2],{lens with id := 3})]

#guard rejectPairs.auditTree [[2],[4],[],[3],[1]] mixed ==
  [.missing [4], .missing [3], .unknown [2] 3, .ineligible [1] 0,
   .incompatible [2] [], .incompatible [] [2],
   .incompatible [2] [1], .incompatible [1] [2],
   .incompatible [] [1], .incompatible [1] []]
