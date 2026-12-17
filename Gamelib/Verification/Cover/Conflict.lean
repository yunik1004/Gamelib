import Gamelib.Verification.Cover.Basic
import Gamelib.Verification.Cover.Search
import Gamelib.Verification.Assignment.Isolation

namespace Gamelib.Cover
variable {C I : Type} [DecidableEq C]

variable (allowed : I → List (List C))

/-- Isolate one irreducible conflict with all cells optional. A malformed board
with duplicate cells fails even for the empty item list. -/
def conflict? (board : List C) (items : List I) : Option (List I) :=
  let test := fun xs => (pack? allowed board xs).isSome
  if test items then none else some (Assignment.isolate test items)

theorem conflict_none_iff (board : List C) (items : List I) :
    conflict? allowed board items = none ↔ (pack? allowed board items).isSome := by
  cases h : pack? allowed board items <;> simp [conflict?,h]

theorem conflict_minimal {board : List C} {items core : List I}
    (hit : conflict? allowed board items = some core) :
    core.Sublist items ∧ ¬ (pack? allowed board core).isSome ∧
      ∀ xs, xs.Sublist core → xs.length < core.length → (pack? allowed board xs).isSome := by
  unfold conflict? at hit
  dsimp only at hit
  split at hit
  · contradiction
  · rename_i bad
    cases hit
    exact Assignment.isolate_spec (fun xs => (pack? allowed board xs).isSome)
      (fun xs => (pack? allowed board xs).isSome = true) (fun _ => Iff.rfl)
      (fun sub => pack_sublist allowed sub) items bad

/-- Hold the inventory fixed and isolate an irreducible set of required cells.
An empty conflict means the items fail even with every cell optional. -/
def coverageConflict? (board : List C) (items : List I) (spare : C → Bool) : Option (List C) :=
  if (pack? allowed board items spare).isSome then none
  else some (Assignment.isolate
    (fun required : List C => (pack? allowed board items (fun c => !required.contains c)).isSome)
    (board.filter fun c => !spare c))

theorem coverageConflict_none_iff (board : List C) (items : List I) (spare : C → Bool) :
    coverageConflict? allowed board items spare = none ↔ (pack? allowed board items spare).isSome := by
  cases h : pack? allowed board items spare <;> simp [coverageConflict?,h]

theorem coverageConflict_minimal {board core : List C} {items : List I} {spare : C → Bool}
    (hit : coverageConflict? allowed board items spare = some core) :
    core.Sublist (board.filter fun c => !spare c) ∧
    ¬ (pack? allowed board items (fun c => !core.contains c)).isSome ∧
    ∀ xs : List C, xs.Sublist core → xs.length < core.length →
      (pack? allowed board items (fun c => !xs.contains c)).isSome := by
  unfold coverageConflict? at hit
  split at hit
  · contradiction
  · rename_i bad
    cases hit
    let test := fun xs : List C => (pack? allowed board items (fun c => !xs.contains c)).isSome
    refine Assignment.isolate_spec test (fun xs => test xs = true) (fun _ => Iff.rfl) ?_ _ ?_
    · intro xs ys sub ok
      apply pack_relax allowed _ ok
      intro c _ free
      simp at free ⊢
      exact fun mem => free (sub.subset mem)
    · intro ok
      apply bad
      apply pack_relax allowed _ ok
      intro c mem free
      simpa [mem] using free

theorem coverageConflict_empty_iff (board : List C) (items : List I) (spare : C → Bool) :
    coverageConflict? allowed board items spare = some [] ↔ pack? allowed board items = none := by
  constructor
  · intro hit
    have bad := (coverageConflict_minimal allowed hit).2.1
    simpa using bad
  · intro bad
    cases hit : coverageConflict? allowed board items spare with
    | none =>
      have ok := (coverageConflict_none_iff allowed _ _ _).mp hit
      have free := pack_relax allowed (after := fun _ => true) (by simp) ok
      rw [bad] at free
      contradiction
    | some core =>
      cases core with
      | nil => rfl
      | cons c rest =>
        have free := (coverageConflict_minimal allowed hit).2.2 [] (List.nil_sublist _) (by simp)
        simp [bad] at free

end Gamelib.Cover
