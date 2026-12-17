import Gamelib.Core.SublistCost
import Std.Data.HashSet

/-! Find a minimum-cost set of editable rows to delete under an inclusive budget. -/

namespace Gamelib.Assignment

variable {A B : Type}

/-- Delete original zero-based positions together. Repeated or out-of-range
positions have no additional effect. Surviving rows retain their order. -/
def removeRows (rows : List A) (ids : List Nat) : List A :=
  if ids.isEmpty then rows
  else
    let deleted := Std.HashSet.ofList ids
    rows.zipIdx.filterMap fun (row,i) => if deleted.contains i then none else some row

theorem removeRows_eq (rows : List A) (ids : List Nat) :
    removeRows rows ids =
      rows.zipIdx.filterMap fun (row,i) => if ids.contains i then none else some row := by
  cases ids <;> simp [removeRows]

@[simp] theorem removeRows_nil (rows : List A) : removeRows rows [] = rows := by
  rfl

theorem removeRows_sublist (rows : List A) {ys zs : List Nat} (sub : ys.Sublist zs) :
    (removeRows rows zs).Sublist (removeRows rows ys) := by
  rw [removeRows_eq,removeRows_eq]
  generalize rows.zipIdx = pairs
  induction pairs with
  | nil => exact .slnil
  | cons p ps ih =>
    obtain ⟨x,i⟩ := p
    by_cases y : i ∈ ys
    · simpa [y,sub.subset y] using ih
    by_cases z : i ∈ zs
    · simpa [y,z] using ih.cons x
    · simpa [y,z] using ih.cons_cons x

variable (solve : List A → Option B) (editable : Nat → Bool) (cost : Nat → Nat)
  (budget : Nat) (rows : List A)
  (down : ∀ {xs ys}, ys.Sublist xs → (solve xs).isSome → (solve ys).isSome)

private def passes (ids : List Nat) := (solve (removeRows rows ids)).isSome

/-- Minimize the cost of deleting editable rows so that the solver succeeds.
Return `some []` for an accepted input and `none` if no repair fits the budget.
On ties, keep the earliest row where two repairs differ. The solver must
preserve success when rows are removed. -/
def repairByDeletion? (down : ∀ {xs ys}, ys.Sublist xs → (solve xs).isSome → (solve ys).isSome) :=
  SublistCost.cheapestUpward? cost ((List.range rows.length).filter editable)
    (passes solve rows) budget (fun _ _ sub => down (removeRows_sublist rows sub))

/-- Pruning preserves the same indices as searching all editable subsequences. -/
theorem repairByDeletion_eq :
    repairByDeletion? solve editable cost budget rows down =
      SublistCost.cheapest? cost ((List.range rows.length).filter editable)
        (fun ids => (solve (removeRows rows ids)).isSome) budget :=
  SublistCost.cheapestUpward_eq ..

theorem repairByDeletion_empty (ok : (solve rows).isSome) :
    repairByDeletion? solve editable cost budget rows down = some [] := by
  rw [repairByDeletion_eq]
  apply SublistCost.cheapest_empty
  exact ok

/-- A successful repair can answer any new budget query by checking its
price. This preserves deletion indices even if several repairs tie. -/
theorem repairByDeletion_change_budget {budget : Nat} {ids : List Nat}
    (hit : repairByDeletion? solve editable cost budget rows down = some ids) (next : Nat) :
    repairByDeletion? solve editable cost next rows down =
      if (ids.map cost).sum ≤ next then some ids else none := by
  rw [repairByDeletion_eq] at hit ⊢
  exact SublistCost.cheapest_change_budget cost hit next

theorem repairByDeletion_spec (P : List A → Prop) (check : ∀ xs, (solve xs).isSome ↔ P xs) :
    let allowed := (List.range rows.length).filter editable
    let works := fun ids => P (removeRows rows ids)
    match repairByDeletion? solve editable cost budget rows down with
    | none => ∀ ids, ids.Sublist allowed → works ids → budget < (ids.map cost).sum
    | some ids => ids.Sublist allowed ∧ works ids ∧ (ids.map cost).sum ≤ budget ∧
        ∀ other, other.Sublist allowed → works other → (ids.map cost).sum ≤ (other.map cost).sum := by
  rw [repairByDeletion_eq]
  have spec := SublistCost.cheapest_spec cost ((List.range rows.length).filter editable)
    (passes solve rows) budget
  unfold passes at spec
  cases h : SublistCost.cheapest? _ _ _ _ <;> rw [h] at spec <;> simpa only [check] using spec

/-- Failure rules out every allowed repair within the inclusive budget. -/
theorem repairByDeletion_none_iff :
    repairByDeletion? solve editable cost budget rows down = none ↔
      ∀ ids, ids.Sublist ((List.range rows.length).filter editable) →
        (ids.map cost).sum ≤ budget → solve (removeRows rows ids) = none := by
  have spec := repairByDeletion_spec solve editable cost budget rows down
    (fun xs => (solve xs).isSome) (fun _ => Iff.rfl)
  cases h : repairByDeletion? solve editable cost budget rows down <;> rw [h] at spec
  · refine ⟨fun _ ids allowed affordable => ?_,fun _ => rfl⟩
    cases e : solve (removeRows rows ids) with
    | none => rfl
    | some result => exact (Nat.not_lt_of_ge affordable (spec ids allowed (by simp [e]))).elim
  · rename_i ids
    refine ⟨by simp,fun impossible => ?_⟩
    have fail := impossible ids spec.1 spec.2.2.1
    have ok := spec.2.1
    simp [fail] at ok

end Gamelib.Assignment
