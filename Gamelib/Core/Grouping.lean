import Gamelib.Core.Foundation
import Std.Data.HashSet
import Std.Data.TreeMap

namespace Gamelib

section Distinct
variable {α : Type} [BEq α] [Hashable α]

private def collectDistinct (seen : Std.HashSet α) (out : List α) : List α → List α
  | [] => out.reverse
  | n :: ns =>
    if n ∈ seen then collectDistinct seen out ns else collectDistinct (seen.insert n) (n :: out) ns

private theorem collectDistinct_eq [LawfulBEq α] (ns out : List α) (seen : Std.HashSet α)
    (ok : ∀ n, n ∈ seen ↔ n ∈ out) :
    collectDistinct seen out ns = List.eraseDupsBy.loop (· == ·) ns out := by
  induction ns generalizing seen out with
  | nil => rfl
  | cons n ns ih =>
    rw [collectDistinct,List.eraseDupsBy.loop]
    have eq : out.any (n == ·) = true ↔ n ∈ seen := by simp [ok]
    cases h : out.any (n == ·)
    · rw [ite_eq_right (by simp [h] at eq; exact eq)]
      exact ih _ _ (by simp [ok]; grind)
    · rw [ite_eq_left (eq.mp h)]
      exact ih _ _ ok

private theorem collectDistinct_length (seen : Std.HashSet α) (out xs : List α) :
    (collectDistinct seen out xs).length ≤ out.length + xs.length := by
  induction xs generalizing seen out with
  | nil => simp [collectDistinct]
  | cons x xs ih =>
    rw [collectDistinct,List.length_cons]
    split
    · exact Nat.le_trans (ih seen out) (by omega)
    · have h := ih (seen.insert x) (x :: out)
      rw [List.length_cons] at h
      omega

/-- Keep the first occurrence of each value in input order using a hash set. -/
def distinctFirst (xs : List α) := collectDistinct ∅ [] xs

theorem distinctFirst_eq [LawfulBEq α] (xs : List α) :
    distinctFirst xs = xs.eraseDups :=
  collectDistinct_eq _ [] ∅ (by simp)

theorem distinctFirst_length (xs : List α) :
    (distinctFirst xs).length ≤ xs.length := by
  simpa [distinctFirst] using collectDistinct_length ∅ [] xs

theorem find_distinctFirst [LawfulBEq α] (xs : List α) (test : α → Bool) :
    (distinctFirst xs).find? test = xs.find? test := by
  rw [distinctFirst_eq,← List.head?_filter,← List.head?_filter,filter_eraseDups]
  cases xs.filter test <;> simp [List.eraseDups_cons]

theorem findSome_distinctFirst [LawfulBEq α] {β : Type} (xs : List α) (f : α → Option β) :
    (distinctFirst xs).findSome? f = xs.findSome? f := by
  have eq (ys : List α) :
      ys.findSome? f = (ys.find? fun x => (f x).isSome).bind f := by
    induction ys with
    | nil => rfl
    | cons y ys ih => cases h : f y <;> simp [h,ih]
  rw [eq,eq,find_distinctFirst]

end Distinct

section DistinctBy
variable {K V : Type} [DecidableEq K] [Hashable K] (key : V → K)

private def collectBy (seen : Std.HashSet K) (out : List V) : List V → List V
  | [] => out.reverse
  | x::xs =>
    if key x ∈ seen then collectBy seen out xs
    else collectBy (seen.insert (key x)) (x::out) xs

/-- Retain the first representative of each key in input order. -/
def distinctFirstBy (xs : List V) := collectBy key ∅ [] xs

private theorem collectBy_spec (xs out : List V) (seen : Std.HashSet K)
    (ok : ∀ k, k ∈ seen ↔ k ∈ out.map key) :
    (∀ x ∈ collectBy key seen out xs, x ∈ out ∨ x ∈ xs) ∧
    ∀ k ∈ xs.map key ++ out.map key, k ∈ (collectBy key seen out xs).map key := by
  induction xs generalizing seen out with
  | nil => simp [collectBy]
  | cons x xs ih =>
    rw [collectBy]
    split
    · rename_i mem
      obtain ⟨sub,cover⟩ := ih out seen ok
      have := (ok _).mp mem
      simp only [List.map_cons,List.mem_cons,List.mem_append] at *
      grind
    · obtain ⟨sub,cover⟩ := ih (x::out) (seen.insert (key x)) (by simp [ok]; grind)
      simp only [List.map_cons,List.mem_cons,List.mem_append] at *
      grind

theorem distinctFirstBy_subset (xs : List V) : distinctFirstBy key xs ⊆ xs := by
  intro x h
  simpa using (collectBy_spec key xs [] ∅ (by simp)).1 x h

theorem distinctFirstBy_cover (xs : List V) :
    xs.map key ⊆ (distinctFirstBy key xs).map key := by
  simpa [List.subset_def,distinctFirstBy] using (collectBy_spec key xs [] ∅ (by simp)).2

private theorem collectBy_nodup (xs out : List V) (seen : Std.HashSet K)
    (ok : ∀ k, k ∈ seen ↔ k ∈ out.map key) (unique : (out.map key).Nodup) :
    ((collectBy key seen out xs).map key).Nodup := by
  induction xs generalizing seen out with
  | nil => simpa [collectBy] using (List.reverse_perm _).nodup_iff.mpr unique
  | cons x xs ih =>
    rw [collectBy]
    split
    · exact ih out seen ok unique
    · rename_i fresh
      exact ih (x :: out) (seen.insert (key x)) (by simp [ok]; grind)
        (List.nodup_cons.mpr ⟨fun mem => fresh ((ok _).mpr mem),unique⟩)

theorem distinctFirstBy_nodup (xs : List V) : ((distinctFirstBy key xs).map key).Nodup :=
  collectBy_nodup key xs [] ∅ (by simp) (by simp)

private theorem collectBy_map {W : Type} (f : W → V) (xs out : List W) (seen : Std.HashSet K) :
    collectBy key seen (out.map f) (xs.map f) =
      (collectBy (key ∘ f) seen out xs).map f := by
  induction xs generalizing seen out with
  | nil => simp [collectBy]
  | cons x xs ih =>
    simp only [List.map_cons,collectBy,Function.comp_apply]
    split
    · exact ih _ _
    · exact ih (x :: out) _

/-- Mapping before grouping preserves the first representative of each key. -/
theorem distinctFirstBy_map {W : Type} (f : W → V) (xs : List W) :
    distinctFirstBy key (xs.map f) = (distinctFirstBy (key ∘ f) xs).map f :=
  collectBy_map key f xs [] ∅

private theorem collectBy_filter (p : K → Bool) (xs out : List V)
    (seen kept : Std.HashSet K) (agree : ∀ k, p k → (k ∈ kept ↔ k ∈ seen)) :
    collectBy key kept (out.filter (p ∘ key)) (xs.filter (p ∘ key)) =
      (collectBy key seen out xs).filter (p ∘ key) := by
  induction xs generalizing out seen kept with
  | nil => simp [collectBy]
  | cons x xs ih =>
    by_cases keep : p (key x)
    · simp only [List.filter_cons,Function.comp_apply,keep,↓reduceIte,collectBy,agree _ keep]
      split
      · exact ih _ _ _ agree
      · simpa [List.filter_cons,keep] using ih (x :: out) (seen.insert (key x))
          (kept.insert (key x)) (by intro k hk; simp [agree k hk])
    · rw [List.filter_cons_of_neg (show ¬(p ∘ key) x from keep),collectBy]
      split
      · exact ih _ _ _ agree
      · simpa [List.filter_cons,keep] using ih (x :: out) (seen.insert (key x)) kept
          (by intro k hk; have ne : key x ≠ k := by grind
              simp [ne,agree k hk])

/-- A filter that depends only on the key preserves the first representative. -/
theorem distinctFirstBy_filter (p : K → Bool) (xs : List V) :
    distinctFirstBy key (xs.filter (p ∘ key)) = (distinctFirstBy key xs).filter (p ∘ key) :=
  collectBy_filter key p xs [] ∅ ∅ (by simp)

end DistinctBy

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

/-- A prepared lookup. Construct it once, then reuse `run` for each query. -/
structure Memoized (A B : Type) where
  run : A → B

section Memo
variable {A B K : Type} [BEq K] [Hashable K] (key : A → K)

private def fill (f : A → B) (table : Std.HashMap K B) (x : A) :=
  if table.contains (key x) then table else table.insert (key x) (f x)

/-- Precompute a pure function once per distinct key. Evaluate unlisted inputs
directly. The key must distinguish inputs with different results. -/
def memoBy [LawfulBEq K] (xs : List A) (f : A → B)
    (_same : ∀ x y, key x = key y → f x = f y) : Memoized A B :=
  let table := xs.foldl (fill key f) ∅
  ⟨fun x => match table[key x]? with
    | some value => value
    | none => f x⟩

theorem memoBy_eq [LawfulBEq K] (xs : List A) (f : A → B)
    (same : ∀ x y, key x = key y → f x = f y) :
    (memoBy key xs f same).run = f := by
  have valid (table : Std.HashMap K B)
      (ok : ∀ x b, table[key x]? = some b → b = f x) :
      ∀ x b, (xs.foldl (fill key f) table)[key x]? = some b → b = f x := by
    induction xs generalizing table with
    | nil => exact ok
    | cons a xs ih =>
      rw [List.foldl_cons]
      apply ih
      intro x b
      unfold fill
      split
      · exact ok x b
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i eq
        intro hit
        exact (Option.some.inj hit).symm.trans (same _ _ (eq_of_beq eq))
      · exact ok x b
  funext x
  simp only [memoBy]
  split
  · exact valid ∅ (by simp) x _ ‹_›
  · rfl

end Memo
end Gamelib
