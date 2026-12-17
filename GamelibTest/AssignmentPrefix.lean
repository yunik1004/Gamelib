import Gamelib.Verification.Assignment.Prefix

namespace GamelibTest.AssignmentPrefix
open Gamelib.Assignment

private def spend (budget : Nat) (costs : List Nat) : Option Nat :=
  if costs.sum ≤ budget then some (budget - costs.sum) else none

#guard prefixConflict? (spend 0) [] == none
#guard singleRepairs? (spend 0) [] == none
#guard prefixConflict? (spend 2) [3,0,3] == some [0]
#guard singleRepairs? (spend 2) [3,0,3] == some []
#guard prefixConflict? (spend 3) [2,0,2,1] == some [0,2]
#guard singleRepairs? (spend 3) [2,0,2,1] == some [0,2]
#guard singleRepairs? (spend 3) [2,0,2,2] == some []

private theorem sum_le {xs ys : List Nat} (sub : ys.Sublist xs) : ys.sum ≤ xs.sum := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [List.sum_cons]; omega
  | cons_cons _ _ ih => rw [List.sum_cons,List.sum_cons]; omega

-- A row repairs an over-budget list exactly when the remaining costs fit.
example (budget : Nat) (costs ids : List Nat)
    (hit : singleRepairs? (spend budget) costs = some ids) (i : Nat) :
    i ∈ ids ↔ i < costs.length ∧ (costs.eraseIdx i).sum ≤ budget := by
  have spec := singleRepairs_spec (spend budget) costs (fun xs => xs.sum ≤ budget)
    (by intro xs; unfold spend; split <;> simp_all)
    (by simp) (fun sub ok => Nat.le_trans (sum_le sub) ok)
  rw [hit] at spec
  exact spec.2.2 i

private def agrees (budget : Nat) (costs : List Nat) : Bool :=
  let indices := List.range costs.length
  let repairs := singleRepairs? (spend budget) costs
  match prefixConflict? (spend budget) costs with
  | none => costs.sum ≤ budget && repairs.isNone
  | some ids =>
    let selected := ids.filterMap fun i => costs[i]?
    let first := indices.find? fun i => (costs.take (i+1)).sum > budget
    ids.getLast? == first && indices.filter (ids.contains ·) == ids &&
      selected.sum > budget &&
      (List.range selected.length).all (fun i => (selected.eraseIdx i).sum ≤ budget) &&
      repairs == some (indices.filter fun i => (costs.eraseIdx i).sum ≤ budget)

#guard (List.range 243).all fun code =>
  let costs := (List.range 5).map fun i => code / 3^i % 3
  (List.range 11).all fun budget => agrees budget costs

end GamelibTest.AssignmentPrefix
