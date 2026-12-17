import Gamelib.Core.Memo
import Std.Data.HashMap

/-! Reuse a computation across inputs with the same key. -/

namespace Gamelib

section First
variable {A K V : Type} [BEq K] [Hashable K] (key : A → K) (value : A → V) (rows : List A)

/-- Index the first value for each key. Later rows with the same key cannot
replace it, even when their values differ. -/
def firstByKey : Std.HashMap K V :=
  rows.foldr (fun row table => table.insert (key row) (value row)) ∅

theorem firstByKey_eq [LawfulBEq K] (k : K) :
    (firstByKey key value rows)[k]? = (rows.find? (fun row => key row == k)).map value := by
  induction rows with
  | nil => simp [firstByKey]
  | cons x xs ih =>
    unfold firstByKey at ih ⊢
    rw [List.foldr_cons,Std.HashMap.getElem?_insert,List.find?_cons,ih]
    cases key x == k <;> rfl

theorem firstByKey_lookup [LawfulBEq K] (k : K) :
    (firstByKey key value rows)[k]? = (rows.map fun a => (key a,value a)).lookup k := by
  rw [firstByKey_eq]
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons,List.map_cons,List.lookup_cons]
    by_cases h : key x = k
    · simp [h]
    · simp [beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr (Ne.symm h),ih]

-- Build values lazily on the first occurrence. The table stays internal
-- because traversal order can differ from that of firstByKey.
@[inline] private def fill (table : Std.HashMap K V) (row : A) :=
  table.alter (key row) fun
    | some v => some v
    | none => some (value row)

@[inline] def Grouping.Internal.buildFirst := rows.foldl (fill key value) ∅

theorem Grouping.Internal.buildFirst_eq [LawfulBEq K] (k : K) :
    (buildFirst key value rows)[k]? = (firstByKey key value rows)[k]? := by
  have extend (table : Std.HashMap K V) :
      (rows.foldl (fill key value) table)[k]? =
        table[k]?.or ((rows.find? (fun row => key row == k)).map value) := by
    induction rows generalizing table with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,fill,Std.HashMap.getElem?_alter,List.find?_cons]
      by_cases eq : key x = k
      · rw [eq]
        simp only [beq_self_eq_true,↓reduceIte]
        cases table[k]? <;> rfl
      · simp [beq_eq_false_iff_ne.mpr eq]
  rw [firstByKey_eq,buildFirst,extend]
  simp

end First

section Memo
variable {A B K : Type} [BEq K] [Hashable K] (key : A → K)

/-- Precompute a pure function once per distinct key. Evaluate unlisted inputs
directly. The key must distinguish inputs with different results. -/
def memoBy [LawfulBEq K] (xs : List A) (f : A → B)
    (_same : ∀ x y, key x = key y → f x = f y) : Memoized A B :=
  let table := Grouping.Internal.buildFirst key f xs
  ⟨fun x => match table[key x]? with
    | some value => value
    | none => f x⟩

theorem memoBy_eq [LawfulBEq K] (xs : List A) (f : A → B)
    (same : ∀ x y, key x = key y → f x = f y) :
    (memoBy key xs f same).run = f := by
  funext x
  simp only [memoBy,Grouping.Internal.buildFirst_eq,firstByKey_eq]
  cases hit : xs.find? (fun row => key row == key x) with
  | none => rfl
  | some y =>
    have eq := List.find?_some hit
    exact same y x (eq_of_beq eq)

@[simp] theorem memoBy_runMany [LawfulBEq K] (xs : List A) (f : A → B)
    (same : ∀ x y, key x = key y → f x = f y) (queries : List A) :
    (memoBy key xs f same).runMany queries = queries.map f := by
  rw [Memoized.runMany_eq, memoBy_eq]

end Memo

end Gamelib
