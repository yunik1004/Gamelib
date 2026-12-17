import Gamelib.Core.Grouping.ConflictSpec
import Std.Data.HashMap

/-! Find the first row that disagrees with the first occurrence of its key. -/

namespace Gamelib

variable {K A V : Type} [DecidableEq K] [Hashable K] [DecidableEq V]
  (key : A → K) (value : A → V)

private def scanKeys (seen : Std.HashMap K A) : List A → Option (A × A)
  | [] => none
  | x :: xs =>
    let k := key x
    match seen[k]? with
    | none => scanKeys (seen.insert k x) xs
    | some first =>
      if value first = value x then scanKeys seen xs else some (first,x)

/-- Stop at the earliest row whose value differs from the first row under
its key. Return that original row and the disagreeing row in this order. -/
def keyConflictIndexed? (xs : List A) := scanKeys key value ∅ xs

open KeyConflicts

private theorem scanKeys_eq (seen : Std.HashMap K A) (before xs : List A)
    (ok : ∀ k, seen[k]? = before.find? (fun a => key a == k)) :
    scanKeys key value seen xs = xs.findSome? (compareFirst key value (before ++ xs)) := by
  induction xs generalizing seen before with
  | nil => rfl
  | cons x xs ih =>
    rw [scanKeys,List.findSome?_cons]
    have first : (before ++ x :: xs).find? (fun a => key a == key x) =
        seen[key x]?.or (some x) := by simp [List.find?_append,ok]
    rw [compareFirst]
    rw [first]
    cases hit : seen[key x]? with
    | none =>
      have next : ∀ k, (seen.insert (key x) x)[k]? =
          (before ++ [x]).find? (fun a => key a == k) := by
        intro k
        rw [Std.HashMap.getElem?_insert,List.find?_append,← ok]
        by_cases h : key x = k
        · subst k
          simp [hit]
        · simp [h]
      simpa using ih _ _ next
    | some y =>
      by_cases eq : value y = value x
      · have next : ∀ k, seen[k]? = (before ++ [x]).find? (fun a => key a == k) := by
          intro k
          rw [List.find?_append,← ok]
          by_cases h : key x = k
          · subst k
            simp [hit]
          · simp [h]
        simpa [eq] using ih _ _ next
      · simp [eq]

theorem keyConflictIndexed?_spec (xs : List A) :
    keyConflictIndexed? key value xs = xs.findSome? (compareFirst key value xs) :=
  scanKeys_eq key value ∅ [] xs (by simp)

/-- Characterize the returned pair by the consistent prefix before its second row. -/
theorem keyConflictIndexed?_eq_some_iff (xs : List A) (x y : A) :
    keyConflictIndexed? key value xs = some (x,y) ↔ KeyConflicts.First key value xs x y := by
  rw [keyConflictIndexed?_spec,KeyConflicts.first_some_iff]

theorem keyConflictIndexed_some {xs : List A} {x y : A}
    (hit : keyConflictIndexed? key value xs = some (x,y)) :
    x ∈ xs ∧ y ∈ xs ∧ key x = key y ∧ value x ≠ value y := by
  rw [keyConflictIndexed?_spec] at hit
  exact KeyConflicts.first_some key value hit

theorem keyConflictIndexed_none (xs : List A) :
    keyConflictIndexed? key value xs = none ↔
      ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → value x = value y := by
  rw [keyConflictIndexed?_spec]
  exact KeyConflicts.first_none key value xs

end Gamelib
