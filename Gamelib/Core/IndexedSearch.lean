/-! Search a list without materializing indexed or filtered rows. -/

namespace Gamelib

/-- Return the first result of `visit` on rows passing `keep`. Count every row
from `i`, including skipped rows, so diagnostics refer to the original positions. -/
def findSomeIndexed? {A B : Type} (keep : A → Bool) (visit : A → Nat → Option B)
    (i : Nat) : List A → Option B
  | [] => none
  | x :: xs =>
    match if keep x then visit x i else none with
    | some issue => some issue
    | none => findSomeIndexed? keep visit (i+1) xs

theorem findSomeIndexed?_eq {A B : Type} (keep : A → Bool) (visit : A → Nat → Option B)
    (i : Nat) (xs : List A) :
    findSomeIndexed? keep visit i xs =
      ((xs.zipIdx i).filter fun (x,_) => keep x).findSome? fun (x,j) => visit x j := by
  induction xs generalizing i with
  | nil => simp [findSomeIndexed?]
  | cons x xs ih =>
    cases h : keep x <;> simp [findSomeIndexed?,h,List.zipIdx_cons,ih,List.findSome?_cons]
    cases visit x i <;> rfl

theorem findSomeIndexed?_all {A B : Type} (visit : A → Nat → Option B)
    (i : Nat) (xs : List A) :
    findSomeIndexed? (fun _ => true) visit i xs =
      ((xs.zipIdx i).filterMap fun (x,j) => visit x j).head? := by
  rw [findSomeIndexed?_eq,List.filter_eq_self.mpr (by simp),List.head?_filterMap]

private def collectIndexed {A B : Type} (visit : A → Nat → Option B)
    (i : Nat) (acc : List B) : List A → List B
  | [] => acc.reverse
  | x :: xs =>
    match visit x i with
    | none => collectIndexed visit (i+1) acc xs
    | some y => collectIndexed visit (i+1) (y :: acc) xs

/-- Collect successful results in input order. Number every input from `start`,
including skipped rows, without allocating an intermediate list of indexed rows. -/
def filterMapIndexed {A B : Type} (visit : A → Nat → Option B) (start : Nat) (xs : List A) :=
  collectIndexed visit start [] xs

theorem filterMapIndexed_eq {A B : Type} (visit : A → Nat → Option B) (start : Nat) (xs : List A) :
    filterMapIndexed visit start xs =
      (xs.zipIdx start).filterMap fun (x,i) => visit x i := by
  suffices ∀ i acc, collectIndexed visit i acc xs = acc.reverse ++
      ((xs.zipIdx i).filterMap fun (x,j) => visit x j) from this start []
  induction xs with
  | nil => simp [collectIndexed]
  | cons x xs ih =>
    intro i acc
    cases h : visit x i <;> simp [collectIndexed,List.zipIdx_cons,h,ih]

theorem head?_filterMapIndexed {A B : Type} (visit : A → Nat → Option B)
    (start : Nat) (xs : List A) :
    (filterMapIndexed visit start xs).head? = findSomeIndexed? (fun _ => true) visit start xs := by
  rw [filterMapIndexed_eq,findSomeIndexed?_all]

theorem mem_filterMapIndexed {A B : Type} (visit : A → Nat → Option B)
    (start : Nat) (xs : List A) (y : B) :
    y ∈ filterMapIndexed visit start xs ↔
      ∃ i x, xs[i]? = some x ∧ visit x (start+i) = some y := by
  rw [filterMapIndexed_eq,List.mem_filterMap]
  simp only [List.mem_iff_getElem?,List.getElem?_zipIdx,
    Option.map_eq_some_iff]
  grind

/-- Zero-based positions of the matching rows in input order. Repeated
values retain their separate positions. -/
def indicesWhere {A : Type} (test : A → Bool) (xs : List A) : List Nat :=
  filterMapIndexed (fun x i => if test x then some i else none) 0 xs

theorem indicesWhere_eq {A : Type} (test : A → Bool) (xs : List A) :
    indicesWhere test xs = (xs.zipIdx.filter fun row => test row.1).map Prod.snd := by
  rw [indicesWhere,filterMapIndexed_eq]
  generalize xs.zipIdx = rows
  induction rows with
  | nil => rfl
  | cons row rows ih => cases h : test row.1 <;> simp [h,ih]

variable {A : Type} (test : A → Bool) (xs : List A)

theorem mem_indicesWhere (i : Nat) :
    i ∈ indicesWhere test xs ↔ ∃ x, xs[i]? = some x ∧ test x := by
  simp [indicesWhere_eq,List.mem_zipIdx_iff_getElem?]

theorem indicesWhere_sublist :
    (indicesWhere test xs).Sublist (List.range xs.length) := by
  rw [indicesWhere_eq,List.range_eq_range',← List.zipIdx_map_snd 0 xs]
  exact List.filter_sublist.map _

theorem indicesWhere_length : (indicesWhere test xs).length = xs.countP test := by
  rw [indicesWhere_eq,List.length_map,← List.countP_eq_length_filter]
  exact (List.countP_map (p := test) (f := Prod.fst) (l := xs.zipIdx)).symm.trans
    (by rw [List.zipIdx_map_fst])

end Gamelib
