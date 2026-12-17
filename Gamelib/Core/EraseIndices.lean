import Gamelib.Core.IndexedSearch
import Std.Data.HashSet

/-! Remove selected occurrences while preserving the order of the remaining rows. -/

namespace Gamelib
variable {A : Type}

/-- Remove rows at the given zero-based positions in the original list.
Indices may appear in any order. Ignore duplicates and out-of-range indices. -/
def eraseIndices (xs : List A) (indices : List Nat) : List A :=
  let removed := Std.HashSet.ofList indices
  filterMapIndexed (fun x i => if removed.contains i then none else some x) 0 xs

theorem eraseIndices_eq (xs : List A) (indices : List Nat) :
    eraseIndices xs indices =
      xs.zipIdx.filterMap fun (x,i) => if i ∈ indices then none else some x := by
  simp [eraseIndices,filterMapIndexed_eq]

private theorem eraseIndices_filter (xs : List A) (indices : List Nat) :
    eraseIndices xs indices =
      (xs.zipIdx.filter fun p => !indices.contains p.2).map Prod.fst := by
  rw [eraseIndices_eq]
  generalize xs.zipIdx = rows
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases h : row.2 ∈ indices <;> simp [h,ih]

theorem eraseIndices_sublist (xs : List A) (indices : List Nat) :
    (eraseIndices xs indices).Sublist xs := by
  rw [eraseIndices_filter]
  conv => rhs; rw [← List.zipIdx_map_fst 0 xs]
  exact List.Sublist.map Prod.fst List.filter_sublist

theorem eraseIndices_indicesWhere (test : A → Bool) (xs : List A) :
    eraseIndices xs (indicesWhere test xs) = xs.filter (fun x => !(test x)) := by
  rw [eraseIndices_filter, List.filter_congr (q := fun p => !test p.1) (by
    intro p hp
    have atRow := List.mem_zipIdx_iff_getElem?.mp hp
    simp [mem_indicesWhere,atRow])]
  conv => rhs; rw [← List.zipIdx_map_fst 0 xs,List.filter_map]
  rfl

end Gamelib
