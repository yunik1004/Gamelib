import Gamelib.Core.Foundation.Checks
import Gamelib.Core.IndexedSearch

/-! Locate failed checks by position in a finite table. Neither labels nor rows
need to be distinct. -/

namespace Gamelib.Check

/-- Zero-based positions in the original row and rule lists. -/
structure TableFailure where
  row : Nat
  rule : Nat
  message : String
  deriving Repr, DecidableEq

variable {S : Type} (rules : List (Check S)) (rows : List S)

private def failureAt (x : S) (i : Nat) (r : Check S) (j : Nat) : Option TableFailure :=
  if r.test x then none else some ⟨i,j,r.message⟩

private def collectRow (x : S) (i j : Nat) (acc : List TableFailure) :
    List (Check S) → List TableFailure
  | [] => acc
  | r :: rs =>
    let next := if r.test x then acc else ⟨i,j,r.message⟩ :: acc
    collectRow x i (j+1) next rs

private def collectRows (i : Nat) (acc : List TableFailure) : List S → List TableFailure
  | [] => acc.reverse
  | x :: xs => collectRows (i+1) (collectRow x i 0 acc rules) xs

/-- Report all failures in row order, then declaration order within each row.
The scan stores only failed cells. -/
def tableFailures : List TableFailure :=
  if rules.isEmpty then [] else collectRows rules 0 [] rows

private theorem collectRow_eq (x : S) (i j : Nat) (acc : List TableFailure) :
    (collectRow x i j acc rules).reverse = acc.reverse ++
      ((rules.zipIdx j).filterMap fun (r,k) => failureAt x i r k) := by
  induction rules generalizing j acc with
  | nil => simp [collectRow]
  | cons r rs ih =>
    rw [collectRow,ih,List.zipIdx_cons,List.filterMap_cons]
    cases h : r.test x <;> simp [failureAt,h]

private theorem tableFailures_eq :
    tableFailures rules rows = rows.zipIdx.flatMap fun (x,i) =>
      rules.zipIdx.filterMap fun (r,j) => failureAt x i r j := by
  unfold tableFailures
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty]
  suffices ∀ i acc, collectRows rules i acc rows = acc.reverse ++
      (rows.zipIdx i).flatMap fun (x,k) =>
        rules.zipIdx.filterMap fun (r,j) => failureAt x k r j from this 0 []
  induction rows with
  | nil => simp [collectRows]
  | cons x xs ih =>
    intro i acc
    simp [collectRows,ih,collectRow_eq,List.zipIdx_cons]

/-- Stop at the first failure without building indexed lists or checking the remaining cells. -/
def firstTableFailure? : Option TableFailure :=
  if rules.isEmpty then none else findSomeIndexed? (fun _ => true) (fun x i =>
    findSomeIndexed? (fun _ => true) (failureAt x i) 0 rules) 0 rows

theorem firstTableFailure_eq_head :
    firstTableFailure? rules rows = (tableFailures rules rows).head? := by
  unfold firstTableFailure?
  split
  · rename_i empty
    simp [tableFailures,empty]
  simp only [tableFailures_eq,findSomeIndexed?_all,List.head?_filterMap,
    List.head?_flatMap]

theorem mem_tableFailures_iff (f : TableFailure) :
    f ∈ tableFailures rules rows ↔
      ∃ x r, rows[f.row]? = some x ∧ rules[f.rule]? = some r ∧
        r.test x = false ∧ f.message = r.message := by
  cases f
  simp [tableFailures_eq,List.mem_zipIdx_iff_getElem?,failureAt]
  grind

private theorem indexed_ordered {A : Type} (xs : List A) :
    xs.zipIdx.Pairwise (fun x y => x.2 < y.2) := by
  have sorted := List.pairwise_lt_range (n := xs.length)
  rw [List.range_eq_range',← List.zipIdx_map_snd 0 xs,List.pairwise_map] at sorted
  exact sorted

/-- Each failed cell appears once, in strictly increasing row and rule order. -/
theorem tableFailures_ordered :
    (tableFailures rules rows).Pairwise fun a b =>
      a.row < b.row ∨ (a.row = b.row ∧ a.rule < b.rule) := by
  rw [tableFailures_eq,List.pairwise_flatMap]
  constructor
  · intro row _
    apply List.pairwise_filterMap.mpr
    apply (indexed_ordered rules).imp
    intro a b lt x hx y hy
    simp [failureAt] at hx hy
    grind
  · apply (indexed_ordered rows).imp
    intro a b lt x hx y hy
    simp [failureAt] at hx hy
    grind

private theorem row_messages (x : S) (i j : Nat) :
    ((rules.zipIdx j).filterMap fun (r,k) => failureAt x i r k).map TableFailure.message =
      failures rules x := by
  induction rules generalizing j with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.test x <;> simp [List.zipIdx_cons,failureAt,h,failures] at ih ⊢ <;> simp [ih]

/-- Dropping positions gives the ordinary failure messages without removing repeats. -/
theorem tableFailures_messages :
    (tableFailures rules rows).map TableFailure.message = rows.flatMap (failures rules) := by
  rw [tableFailures_eq,List.map_flatMap]
  simp only [row_messages]
  exact (List.flatMap_map Prod.fst (failures rules) rows.zipIdx).symm.trans
    (by rw [List.zipIdx_map_fst])

theorem tableFailures_eq_nil_iff :
    tableFailures rules rows = [] ↔ ∀ x ∈ rows, passes rules x := by
  rw [← List.map_eq_nil_iff (f := TableFailure.message),tableFailures_messages,
    List.flatMap_eq_nil_iff]
  simp only [failures_iff,passes_iff]

theorem firstTableFailure_eq_none_iff :
    firstTableFailure? rules rows = none ↔ ∀ x ∈ rows, passes rules x := by
  rw [firstTableFailure_eq_head,List.head?_eq_none_iff,tableFailures_eq_nil_iff]

end Gamelib.Check
