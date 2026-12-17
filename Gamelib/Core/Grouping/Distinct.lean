import Gamelib.Core.Foundation.Lists
import Std.Data.HashSet

/-! Keep the first occurrence of each value or key in input order. -/

namespace Gamelib

private theorem skip_empty_expansion {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (a : α) (f : α → List β) (empty : f a = []) :
    (xs.filter fun b => !(b == a)).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a
    · subst x; simp [empty,ih]
    · simp [h,ih]

/-- Expanding only the first occurrence of each input preserves the order
of the first occurrences of all outputs, even when different inputs overlap. -/
theorem eraseDups_flatMap {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (xs : List α) (f : α → List β) :
    (xs.eraseDups.flatMap f).eraseDups = (xs.flatMap f).eraseDups := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.eraseDups_cons,← filter_eraseDups]
    simp only [List.flatMap_cons,List.eraseDups_append,List.removeAll,List.filter_flatMap]
    rw [skip_empty_expansion,ih]
    simp [List.filter_eq_nil_iff]

private def collectBy {K V : Type} [BEq K] [Hashable K] (key : V → K)
    (seen : Std.HashSet K) (out : List V) : List V → List V
  | [] => out.reverse
  | x::xs =>
    if key x ∈ seen then collectBy key seen out xs
    else collectBy key (seen.insert (key x)) (x::out) xs

private theorem collectBy_suffix {K V : Type} [BEq K] [Hashable K] (key : V → K)
    (seen : Std.HashSet K) (out xs : List V) :
    ∃ ys, ys.Sublist xs ∧ collectBy key seen out xs = out.reverse ++ ys := by
  induction xs generalizing seen out with
  | nil => exact ⟨[],.slnil,by simp [collectBy]⟩
  | cons x xs ih =>
    rw [collectBy]
    split
    · obtain ⟨ys,sub,eq⟩ := ih seen out
      exact ⟨ys,sub.cons x,eq⟩
    · obtain ⟨ys,sub,eq⟩ := ih (seen.insert (key x)) (x :: out)
      exact ⟨x :: ys,sub.cons_cons x,by simpa using eq⟩

section Distinct
variable {α : Type} [BEq α] [Hashable α]

private def scanDuplicate (seen : Std.HashSet α) : List α → Option (Nat × α)
  | [] => none
  | x :: xs =>
    let result := seen.containsThenInsert x
    if result.1 then some (result.2.size,x) else scanDuplicate result.2 xs

private theorem scanDuplicate_none [LawfulBEq α] (seen : Std.HashSet α) (xs : List α) :
    scanDuplicate seen xs = none ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [scanDuplicate]
  | cons x xs ih =>
    simp [scanDuplicate]
    grind

/-- Stop at the first repeated value and return its zero-based position and value.
Until that point the number of distinct values is the length of the prefix. -/
def firstDuplicateIndexed? (xs : List α) : Option (Nat × α) := scanDuplicate ∅ xs

theorem firstDuplicateIndexed?_eq_none_iff [LawfulBEq α] (xs : List α) :
    firstDuplicateIndexed? xs = none ↔ xs.Nodup := by
  simp [firstDuplicateIndexed?,scanDuplicate_none]

private theorem scanDuplicate_evidence [LawfulBEq α] {i : Nat} {x : α}
    (seen : Std.HashSet α) (prior xs : List α) (nd : prior.Nodup)
    (size : seen.size = prior.length) (mem : ∀ y, y ∈ seen ↔ y ∈ prior)
    (hit : scanDuplicate seen xs = some (i,x)) :
    ∃ before rest, prior ++ xs = before ++ x :: rest ∧ i = before.length ∧
      before.Nodup ∧ x ∈ before := by
  induction xs generalizing seen prior with
  | nil => simp [scanDuplicate] at hit
  | cons y ys ih =>
    by_cases h : y ∈ seen
    · simp [scanDuplicate,h,Std.HashSet.size_insert,size] at hit
      exact ⟨prior,ys,by rw [hit.2],hit.1.symm,nd,(mem x).mp (hit.2 ▸ h)⟩
    · simp [scanDuplicate,h] at hit
      have fresh : y ∉ prior := mt (mem y).mpr h
      simpa using ih (seen.insert y) (prior ++ [y])
        (by simp [List.nodup_append,nd]; grind)
        (by simp [Std.HashSet.size_insert,h,size]) (by simp [mem]; grind) hit

theorem firstDuplicateIndexed?_evidence [LawfulBEq α] {xs : List α} {i : Nat} {x : α}
    (h : firstDuplicateIndexed? xs = some (i,x)) :
    ∃ before rest, xs = before ++ x :: rest ∧ i = before.length ∧ before.Nodup ∧ x ∈ before :=
  scanDuplicate_evidence ∅ [] xs (by simp) (by simp) (by simp) h

/-- Check uniqueness with a hash set, stopping at the first repeated value. -/
def nodupIndexed (xs : List α) : Bool := (firstDuplicateIndexed? xs).isNone

theorem nodupIndexed_iff [LawfulBEq α] (xs : List α) :
    nodupIndexed xs = true ↔ xs.Nodup := by
  simp [nodupIndexed,firstDuplicateIndexed?_eq_none_iff]

private theorem collectBy_id_eq [LawfulBEq α] (ns out : List α) (seen : Std.HashSet α)
    (ok : ∀ n, n ∈ seen ↔ n ∈ out) :
    collectBy id seen out ns = List.eraseDupsBy.loop (· == ·) ns out := by
  induction ns generalizing seen out with
  | nil => rfl
  | cons n ns ih =>
    rw [collectBy,List.eraseDupsBy.loop]
    simp only [id_eq]
    have eq : out.any (n == ·) = true ↔ n ∈ seen := by simp [ok]
    cases h : out.any (n == ·)
    · rw [ite_eq_right (by simp [h] at eq; exact eq)]
      exact ih _ _ (by simp [ok]; grind)
    · rw [ite_eq_left (eq.mp h)]
      exact ih _ _ ok

/-- Keep the first occurrence of each value in input order using a hash set. -/
def distinctFirst (xs : List α) := collectBy id ∅ [] xs

theorem distinctFirst_eq [LawfulBEq α] (xs : List α) :
    distinctFirst xs = xs.eraseDups :=
  collectBy_id_eq _ [] ∅ (by simp)

theorem distinctFirst_sublist (xs : List α) : (distinctFirst xs).Sublist xs := by
  obtain ⟨ys,sub,eq⟩ := collectBy_suffix id ∅ [] xs
  simpa [distinctFirst,eq] using sub

theorem distinctFirst_length (xs : List α) :
    (distinctFirst xs).length ≤ xs.length := by
  exact (distinctFirst_sublist xs).length_le

theorem distinctFirst_nodup [LawfulBEq α] (xs : List α) : (distinctFirst xs).Nodup := by
  rw [distinctFirst_eq]
  exact eraseDups_nodup_of_lawful _

theorem distinctFirst_eq_self_iff [LawfulBEq α] (xs : List α) :
    distinctFirst xs = xs ↔ xs.Nodup := by
  constructor
  · intro h
    exact h ▸ distinctFirst_nodup xs
  · intro nd
    apply (distinctFirst_sublist xs).eq_of_length_le
    rw [distinctFirst_eq]
    exact nd.length_le_of_subset fun _ h => List.mem_eraseDups.mpr h

@[simp] theorem distinctFirst_idem [LawfulBEq α] (xs : List α) :
    distinctFirst (distinctFirst xs) = distinctFirst xs :=
  (distinctFirst_eq_self_iff _).mpr (distinctFirst_nodup xs)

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

/-- Retain the first representative of each key in input order. -/
def distinctFirstBy (xs : List V) := collectBy key ∅ [] xs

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

theorem distinctFirstBy_sublist (xs : List V) : (distinctFirstBy key xs).Sublist xs := by
  obtain ⟨ys,sub,eq⟩ := collectBy_suffix key ∅ [] xs
  simpa [distinctFirstBy,eq] using sub

theorem distinctFirstBy_subset (xs : List V) : distinctFirstBy key xs ⊆ xs :=
  (distinctFirstBy_sublist key xs).subset

/-- The retained keys occur in the same order as their first appearances. -/
theorem distinctFirstBy_keys (xs : List V) :
    (distinctFirstBy key xs).map key = (xs.map key).eraseDups := by
  rw [← distinctFirst_eq]
  exact (distinctFirstBy_map id key xs).symm

theorem distinctFirstBy_cover (xs : List V) :
    xs.map key ⊆ (distinctFirstBy key xs).map key := by
  rw [distinctFirstBy_keys]
  exact fun _ h => List.mem_eraseDups.mpr h

theorem distinctFirstBy_nodup (xs : List V) : ((distinctFirstBy key xs).map key).Nodup := by
  rw [distinctFirstBy_keys]
  exact eraseDups_nodup _

theorem distinctFirstBy_eq_self_iff (xs : List V) :
    distinctFirstBy key xs = xs ↔ (xs.map key).Nodup := by
  constructor
  · intro h
    exact h ▸ distinctFirstBy_nodup key xs
  · intro nd
    apply (distinctFirstBy_sublist key xs).eq_of_length_le
    simpa using nd.length_le_of_subset (distinctFirstBy_cover key xs)

@[simp] theorem distinctFirstBy_idem (xs : List V) :
    distinctFirstBy key (distinctFirstBy key xs) = distinctFirstBy key xs :=
  (distinctFirstBy_eq_self_iff key _).mpr (distinctFirstBy_nodup key xs)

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

private theorem collectBy_prepend (xs out : List V) (seen : Std.HashSet K) (x : V) :
    collectBy key seen (out ++ [x]) xs = x :: collectBy key seen out xs := by
  induction xs generalizing out seen with
  | nil => simp [collectBy]
  | cons y ys ih =>
    rw [collectBy,collectBy]
    split
    · exact ih out seen
    · exact ih (y :: out) _

/-- The head represents its key. Later rows with the same key drop out. -/
theorem distinctFirstBy_cons (x : V) (xs : List V) :
    distinctFirstBy key (x :: xs) =
      x :: distinctFirstBy key (xs.filter fun y => !(key y == key x)) := by
  have skip (ys out : List V) (seen marked : Std.HashSet K)
      (mem : ∀ k, k ∈ marked ↔ k = key x ∨ k ∈ seen) :
      collectBy key marked out ys =
        collectBy key seen out (ys.filter fun y => !(key y == key x)) := by
    induction ys generalizing seen marked out with
    | nil => rfl
    | cons y ys ih =>
      by_cases eq : key y = key x
      · simpa [collectBy,eq,mem] using ih out seen marked mem
      · simp only [List.filter_cons, Bool.not_eq_true', beq_eq_false_iff_ne.mpr eq,
          ↓reduceIte, collectBy, mem, eq, false_or]
        split
        · exact ih _ _ _ mem
        · apply ih
          intro k
          simp [mem]
          grind
  rw [distinctFirstBy,collectBy]
  simp only [Std.HashSet.not_mem_empty, ↓reduceIte]
  rw [show [x] = [] ++ [x] from rfl, collectBy_prepend]
  exact congrArg (x :: ·) (skip xs [] ∅ _ (by simp; grind))

theorem distinctFirstBy_head? (xs : List V) :
    (distinctFirstBy key xs).head? = xs.head? := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨ys,_,eq⟩ := collectBy_suffix key ((∅ : Std.HashSet K).insert (key x)) [x] xs
    rw [distinctFirstBy,collectBy]
    simp [eq]

/-- A search that tests only the key finds the same original row after grouping. -/
theorem find_distinctFirstBy (test : K → Bool) (xs : List V) :
    (distinctFirstBy key xs).find? (test ∘ key) = xs.find? (test ∘ key) := by
  rw [← List.head?_filter,← List.head?_filter,← distinctFirstBy_filter,distinctFirstBy_head?]

end DistinctBy

end Gamelib
