import Gamelib.Verification.Assignment.Deletion

namespace GamelibTest.AssignmentDeletion
open Gamelib.Assignment

#guard removeRows ["A","B","A","C"] [2,0,2,9] == ["B","C"]
#guard removeRows (List.range 20000) (List.range 19999).reverse == [19999]

private def pack (items : List Nat) : Option Nat :=
  if items.sum ≤ 3 then some (3-items.sum) else none

private theorem pack_down {xs ys : List Nat} (sub : ys.Sublist xs)
    (ok : (pack xs).isSome) : (pack ys).isSome := by
  have le : ys.sum ≤ xs.sum := by
    clear ok
    induction sub with
    | slnil => exact Nat.le_refl _
    | cons _ _ ih => rw [List.sum_cons]; omega
    | cons_cons _ _ ih => rw [List.sum_cons,List.sum_cons]; omega
  simp [pack] at ok ⊢
  omega

example (rows ids : List Nat) (budget next : Nat)
    (hit : repairByDeletion? pack (· != 1) id budget rows pack_down = some ids) :
    repairByDeletion? pack (· != 1) id next rows pack_down =
      if ids.sum ≤ next then some ids else none := by
  simpa using repairByDeletion_change_budget pack (· != 1) id rows pack_down hit next

-- Enumerate deletion masks in tie order. The most significant bit controls
-- the earliest row, so a zero at the first difference keeps that row.
private def reference (rows : List Nat) (editable : Nat → Bool) (cost : Nat → Nat)
    (budget : Nat) : Option (List Nat) := Id.run do
  let mut best := none
  let mut bound := budget+1
  for mask in [:16] do
    let drop := fun i => mask.testBit (3-i)
    let ids := (List.range 4).filter drop
    let total := (ids.map cost).sum
    if total < bound && ids.all editable then
      let kept : List Nat := rows.zipIdx.filterMap fun (v,i) => if drop i then none else some v
      if kept.sum ≤ 3 then
        best := some ids
        bound := total
  return best

#guard Id.run do
  for code in [:81] do
    let rows := (List.range 4).map fun i => code / 3^i % 3
    for editable in [fun _ => true, (· != 1), fun _ => false] do
      for cost in [fun _ => 0, fun _ => 1, fun i => i % 3] do
        for budget in [:5] do
          let got := repairByDeletion? pack editable cost budget rows pack_down
          unless got == reference rows editable cost budget do return false
  return true

end GamelibTest.AssignmentDeletion
