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

theorem keyConflict_some {xs : List A} {x y : A}
    (hit : keyConflict? key value xs = some (x,y)) :
    x ∈ xs ∧ y ∈ xs ∧ key x = key y ∧ value x ≠ value y := by
  unfold keyConflict? at hit
  obtain ⟨before,a,after,rows,bad,_⟩ := List.findSome?_eq_some_iff.mp hit
  rw [groupByKey_lookup] at bad
  split at bad
  · rename_i b first
    split at bad
    · cases bad
    cases bad
    have mem := List.mem_filter.mp (List.mem_of_mem_head? first)
    exact ⟨mem.1,by simp [rows],beq_iff_eq.mp mem.2,by assumption⟩
  · cases bad

theorem keyConflict_none (xs : List A) :
    keyConflict? key value xs = none ↔
      ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → value x = value y := by
  constructor
  · intro clear
    unfold keyConflict? at clear
    have agree (x : A) (mem : x ∈ xs) :
        ∃ a, ((groupByKey key xs).getD (key x) []).head? = some a ∧ value a = value x := by
      have check := List.findSome?_eq_none_iff.mp clear x mem
      have inside : x ∈ (groupByKey key xs).getD (key x) [] := by
        simp [groupByKey_lookup,mem]
      cases h : (groupByKey key xs).getD (key x) [] with
      | nil => simp [h] at inside
      | cons a rest =>
        refine ⟨a,rfl,?_⟩
        simpa [h] using check
    intro x hx y hy same
    obtain ⟨a,left,l⟩ := agree x hx
    obtain ⟨b,right,r⟩ := agree y hy
    rw [same,right] at left
    cases left
    exact l.symm.trans r
  · intro consistent
    cases h : keyConflict? key value xs with
    | none => rfl
    | some pair =>
      obtain ⟨x,y⟩ := pair
      obtain ⟨hx,hy,same,bad⟩ := keyConflict_some key value h
      exact (bad (consistent x hx y hy same)).elim

end Conflict
end Gamelib
