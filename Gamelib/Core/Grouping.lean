import Std.Data.TreeMap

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

end Gamelib
