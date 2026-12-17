import Gamelib.Core.Grouping.ConflictSpec
import Std.Data.TreeMap

/-! Group rows by ordered keys and report the first conflicting value. -/

namespace Gamelib

variable {K A : Type} [Ord K] (key : A → K)

/-- Group by ordered key. Each group retains duplicates and input order. -/
def groupByKey (xs : List A) : Std.TreeMap K (List A) :=
  xs.foldr (fun x m => m.alter (key x) (fun old => some (x :: old.getD []))) ∅

variable [Std.TransOrd K] [Std.LawfulEqOrd K]

theorem groupByKey_lookup [BEq K] [LawfulBEq K] (xs : List A) (k : K) :
    (groupByKey key xs).getD k [] = xs.filter fun x => key x == k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold groupByKey at ih ⊢
    simp [Std.TreeMap.getD_alter]
    by_cases h : key x = k <;> simp [h,Std.TreeMap.getD_eq_getD_getElem?] at * <;> exact ih

theorem mem_groupByKey (xs : List A) (k : K) :
    k ∈ groupByKey key xs ↔ ∃ x ∈ xs, key x = k := by
  induction xs with
  | nil => simp [groupByKey]
  | cons x xs ih =>
    unfold groupByKey at ih ⊢
    simp [Std.TreeMap.mem_alter,ih]
    grind


section Conflict
variable {V : Type} [DecidableEq V] (value : A → V)

/-- Compare each row with the first row under its key. Return the first
disagreement in input order, retaining both original rows. -/
def keyConflict? (xs : List A) : Option (A × A) :=
  let groups := groupByKey key xs
  xs.findSome? fun x =>
    match (groups.getD (key x) []).head? with
    | some y => if value y = value x then none else some (y,x)
    | none => none

variable [BEq K] [LawfulBEq K]

theorem keyConflict?_spec (xs : List A) :
    keyConflict? key value xs = xs.findSome? (KeyConflicts.compareFirst key value xs) := by
  unfold keyConflict?
  simp only [groupByKey_lookup,List.head?_filter]
  rfl

/-- Characterize the returned pair by the consistent prefix before its second row. -/
theorem keyConflict?_eq_some_iff (xs : List A) (x y : A) :
    keyConflict? key value xs = some (x,y) ↔ KeyConflicts.First key value xs x y := by
  rw [keyConflict?_spec,KeyConflicts.first_some_iff]

theorem keyConflict_some {xs : List A} {x y : A}
    (hit : keyConflict? key value xs = some (x,y)) :
    x ∈ xs ∧ y ∈ xs ∧ key x = key y ∧ value x ≠ value y := by
  rw [keyConflict?_spec] at hit
  exact KeyConflicts.first_some key value hit

theorem keyConflict_none (xs : List A) :
    keyConflict? key value xs = none ↔
      ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → value x = value y := by
  rw [keyConflict?_spec]
  exact KeyConflicts.first_none key value xs

end Conflict

end Gamelib
