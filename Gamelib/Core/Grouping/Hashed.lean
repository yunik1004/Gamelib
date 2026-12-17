import Std.Data.HashMap

/-! Group projected values by key while preserving input order within each group. -/

namespace Gamelib

variable {A K V : Type} [BEq K] [Hashable K] (key : A → K) (value : A → V)

/-- Count each key without retaining its rows. Missing keys have count zero via `getD 0`. -/
def countByKey (xs : List A) : Std.HashMap K Nat :=
  xs.foldr (fun x table =>
    let k := key x
    table.insert k (table[k]?.getD 0 + 1)) ∅

theorem countByKey_lookup [LawfulBEq K] (xs : List A) (k : K) :
    (countByKey key xs)[k]?.getD 0 = (xs.map key).count k := by
  induction xs with
  | nil => simp [countByKey]
  | cons x xs ih =>
    unfold countByKey at ih ⊢
    simp only [List.foldr_cons,Std.HashMap.getElem?_insert,List.map_cons,List.count_cons]
    by_cases h : key x = k <;> simp [h,ih]

/-- Store every value under its key, including duplicates. Use `id` to retain
whole rows. The hash table does not specify an iteration order across keys. -/
def groupValuesByKey (xs : List A) : Std.HashMap K (List V) :=
  xs.foldr (fun x m => m.alter (key x) (fun old => some (value x :: old.getD []))) ∅

theorem groupValuesByKey_lookup [LawfulBEq K] (xs : List A) (k : K) :
    (groupValuesByKey key value xs).getD k [] =
      (xs.filter fun x => key x == k).map value := by
  induction xs with
  | nil => simp [groupValuesByKey]
  | cons x xs ih =>
    unfold groupValuesByKey at *
    simp only [Std.HashMap.getD_eq_getD_getElem?] at *
    by_cases eq : key x = k <;> simp [Std.HashMap.getElem?_alter,eq,ih]

theorem mem_groupValuesByKey [LawfulBEq K] (xs : List A) (k : K) :
    k ∈ groupValuesByKey key value xs ↔ ∃ x ∈ xs, key x = k := by
  induction xs with
  | nil => simp [groupValuesByKey]
  | cons x xs ih =>
    unfold groupValuesByKey at ih ⊢
    simp [Std.HashMap.mem_alter,ih]
    grind

theorem groupValuesByKey_id [LawfulBEq K] (xs : List A) (k : K) :
    (groupValuesByKey key id xs).getD k [] = xs.filter fun x => key x == k := by
  simp [groupValuesByKey_lookup]

theorem groupValuesByKey_snd [LawfulBEq K] [DecidableEq K] (xs : List (K × V)) (k : K) :
    (groupValuesByKey Prod.fst Prod.snd xs).getD k [] =
      xs.filterMap fun p => if p.1 = k then some p.2 else none := by
  rw [groupValuesByKey_lookup]
  induction xs with
  | nil => rfl
  | cons p ps ih => by_cases h : p.1 = k <;> simp [h,ih]

end Gamelib
