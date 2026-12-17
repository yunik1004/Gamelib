/-! Select the first item with a minimum score without comparing the items themselves. -/

namespace Gamelib

/-- A nonempty list yields a member whose score is at most every other score. -/
theorem minOn?_spec {α β : Type} [LE β] [DecidableLE β] [Std.IsLinearPreorder β]
    (f : α → β) (xs : List α) :
    match xs.minOn? f with
    | none => ∀ s, s ∉ xs
    | some s => s ∈ xs ∧ ∀ q ∈ xs, f s ≤ f q := by
  cases h : xs.minOn? f with
  | none =>
    intro s m
    have found := List.isSome_minOn?_of_mem (f := f) m
    simp [h] at found
  | some s =>
    refine ⟨List.minOn?_mem h,fun q m => ?_⟩
    have best := List.apply_get_minOn?_le_of_mem (f := f) m
    rw [Option.get_of_eq_some _ h] at best
    exact best

/-- Filtering leaves no winner exactly when every item fails the eligibility check. -/
theorem minOn?_filter_spec {α β : Type} [LE β] [DecidableLE β] [Std.IsLinearPreorder β]
    (f : α → β) (eligible : α → Bool) (xs : List α) :
    match (xs.filter eligible).minOn? f with
    | none => ∀ x ∈ xs, eligible x = false
    | some x => x ∈ xs ∧ eligible x ∧ ∀ y ∈ xs, eligible y → f x ≤ f y := by
  have spec := minOn?_spec f (xs.filter eligible)
  cases hit : (xs.filter eligible).minOn? f <;> rw [hit] at spec <;>
    simpa [and_assoc] using spec

/-- The selected minimum is the first entry with its score. -/
theorem minOn?_first {α β : Type} [LE β] [DecidableLE β] [Std.IsLinearPreorder β]
    [BEq β] [LawfulBEq β] {xs : List α} {f : α → β} {x : α} (hit : xs.minOn? f = some x) :
    xs.find? (fun y => f y == f x) = some x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.minOn?_cons] at hit
    cases tail : xs.minOn? f with
    | none =>
      simp [tail] at hit
      simp [hit]
    | some b =>
      by_cases le : f a ≤ f b
      · simp [tail,minOn,le] at hit
        simp [hit]
      · simp [tail,minOn,le] at hit
        subst x
        have ne : f a ≠ f b := fun eq => le (eq ▸ Std.le_refl _)
        simp [ne,ih tail]

/-- For linearly ordered scores, minimality and first occurrence characterize the winner. -/
theorem minOn?_eq_some_iff {α β : Type} [LE β] [DecidableLE β] [Std.IsLinearOrder β]
    [BEq β] [LawfulBEq β] (f : α → β) (xs : List α) (x : α) :
    xs.minOn? f = some x ↔ (∀ y ∈ xs, f x ≤ f y) ∧
      xs.find? (fun y => f y == f x) = some x := by
  have spec := minOn?_spec f xs
  constructor
  · intro hit
    rw [hit] at spec
    exact ⟨spec.2,minOn?_first hit⟩
  · rintro ⟨least,first⟩
    have mem := List.mem_of_find?_eq_some first
    cases hit : xs.minOn? f with
    | none => rw [hit] at spec; exact False.elim (spec x mem)
    | some y =>
      rw [hit] at spec
      have eq := Std.le_antisymm (least y spec.1) (spec.2 x mem)
      rw [eq,minOn?_first hit] at first
      exact first

end Gamelib
