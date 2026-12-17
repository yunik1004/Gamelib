import Gamelib.Presentation.Hierarchy.Paths

namespace HierarchyPathsTest
open Gamelib

private def single := [[],[0],[0,2]]

#guard AssetPlan.validLayout single.reverse
#guard !AssetPlan.validLayout ([] : List (List Nat))
#guard !AssetPlan.validLayout [[],[0,2]]
#guard !AssetPlan.validLayout (single ++ [[]])

#guard AssetPlan.missingPath? ([] : List (List Nat)) == some []
#guard AssetPlan.missingPath? [[0,2]] == some []
#guard AssetPlan.missingPath? [[],[1,2],[0,2]] == some [1]
#guard AssetPlan.missingPath? [[0,2],[0],[],[0]] == none

#guard AssetPlan.completePaths ([] : List (List Nat)) == [[]]
#guard AssetPlan.completePaths [[0,2],[0],[0,3]] == [[],[0],[0,2],[0,3]]
#guard AssetPlan.pathLayouts [[0,2]] [[],[0],[0,2]] == [single]
#guard AssetPlan.pathLayouts [] [[0],[0,2],[0]] == [single,[[],[0]],[[]]]
#guard AssetPlan.pathLayouts [[0,2]] [[1,2]] ==
  [[[],[0],[0,2],[1],[1,2]],single]

private def slotCost (p : List Nat) := if p.isEmpty then 0 else p.length
#guard AssetPlan.pathLayoutsWithin [[0,2]] [[1,2]] slotCost 2 == []
#guard AssetPlan.pathLayoutsWithin [[0,2]] [[1,2]] slotCost 3 == [single]
#guard AssetPlan.pathLayoutsWithin [[0,2]] [[0],[0,3]] slotCost 5 ==
  [[[],[0],[0,2],[0,3]],single]
#guard AssetPlan.pathLayoutsWithin ([] : List (List Nat)) [] (fun _ => 1) 0 == []
#guard AssetPlan.pathLayoutsWithin [] [[0],[1]] (fun _ => 0) 0 ==
  AssetPlan.pathLayouts [] [[0],[1]]
#guard AssetPlan.pathLayoutsWhere [] [[0],[1],[2]] (fun ps => ps.length ≤ 2)
  (fun sub ok => decide_eq_true (Nat.le_trans sub.length_le (of_decide_eq_true ok))) ==
  [[[],[0]],[[],[1]],[[],[2]],[[]]]

-- The unbounded design has 2^48 layouts. Only the root and single attachments fit.
private def independent := (List.range 48).map fun i => [i]
example : AssetPlan.pathLayoutsWithin [] independent (fun _ => 1) 2 =
    independent.map (fun p => [[],p]) ++ [[[]]] := by native_decide

-- A chain of 24 optional endpoints yields one layout for each depth.
private def chainEnds := (List.range 24).map fun i => List.replicate (i+1) 0
example : (AssetPlan.pathLayouts [] chainEnds).map List.length =
    (List.range 25).reverse.map (· + 1) := by native_decide

end HierarchyPathsTest
