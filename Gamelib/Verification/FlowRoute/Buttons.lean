import Gamelib.Core.Grouping.Memo
import Std.Data.HashMap
import Std.Data.HashSet

/-! Edit button lists and prepare lookups without a transition table. -/

namespace Gamelib.Transitions

variable {S A : Type} [DecidableEq S] [DecidableEq A] (buttons : S → List A)

/-- Changes to the enabled action list on one screen. -/
structure ButtonChanges (A : Type) where
  enable : List A
  disable : List A
  deriving Repr, DecidableEq

/-- Remove all occurrences of disabled actions, retaining the order and
multiplicity of the others. Append newly enabled actions in the given order. -/
def ButtonChanges.apply (changes : ButtonChanges A) (current : List A) : List A :=
  current.filter (fun a => !changes.disable.contains a) ++ changes.enable

/-- Apply the first edit for this screen. Leave unlisted screens unchanged. -/
def applyButtonChanges (changes : List (S × ButtonChanges A)) (s : S) : List A :=
  match changes.lookup s with
  | some edit => edit.apply (buttons s)
  | none => buttons s

/-- Remove previously enabled copies before appending the requested list.
An already present action moves to the end. Duplicates in `enable` remain. -/
def ButtonChanges.repeatable (changes : ButtonChanges A) : ButtonChanges A :=
  { changes with disable := changes.enable ++ changes.disable }

theorem ButtonChanges.apply_repeatable_idem (changes : ButtonChanges A) (current : List A) :
    changes.repeatable.apply (changes.repeatable.apply current) =
      changes.repeatable.apply current := by
  have clear : changes.repeatable.enable.filter
      (fun a => !changes.repeatable.disable.contains a) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    change a ∈ changes.enable at ha
    simp [repeatable,ha]
  simp only [ButtonChanges.apply, List.filter_append, clear, List.append_nil,
    List.filter_filter, Bool.and_self]

theorem ButtonChanges.mem_apply_repeatable (changes : ButtonChanges A) (current : List A) (a : A) :
    a ∈ changes.repeatable.apply current ↔ a ∈ changes.apply current := by
  simp [ButtonChanges.apply,repeatable]
  grind

/-- Convert a saved report once for repeated application. The first edit for
each screen still wins. -/
def repeatableButtonChanges (changes : List (S × ButtonChanges A)) :=
  changes.map fun row => (row.1, row.2.repeatable)

omit [DecidableEq A] in
/-- Converting a report preserves the first matching row for each screen. -/
theorem lookup_repeatableButtonChanges (changes : List (S × ButtonChanges A)) (s : S) :
    (repeatableButtonChanges changes).lookup s = (changes.lookup s).map ButtonChanges.repeatable := by
  induction changes with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨k,edit⟩ := row
    change List.lookup s ((k,edit.repeatable) :: repeatableButtonChanges rest) = _
    rw [List.lookup_cons,List.lookup_cons]
    cases (s == k) <;> simp [ih]

theorem apply_repeatableButtonChanges_idem (changes : List (S × ButtonChanges A)) :
    applyButtonChanges (applyButtonChanges buttons (repeatableButtonChanges changes))
      (repeatableButtonChanges changes) =
    applyButtonChanges buttons (repeatableButtonChanges changes) := by
  funext s
  simp only [applyButtonChanges,lookup_repeatableButtonChanges]
  cases changes.lookup s <;> simp [ButtonChanges.apply_repeatable_idem]

variable [Hashable A] [Hashable S]

/-- A corrected layout that shares prepared edits between screen lookups. -/
structure ButtonLayout (S A : Type) where
  lookup : S → List A

/-- Build the lookup once and reuse the returned layout across screens.
Only the first edit for each screen applies. -/
@[noinline] def prepareButtonChanges (changes : List (S × ButtonChanges A)) : ButtonLayout S A :=
  let edits := firstByKey Prod.fst Prod.snd changes
  let prepared := edits.map fun _ edit => (Std.HashSet.ofList edit.disable,edit.enable)
  ⟨fun s =>
    match prepared[s]? with
    | none => buttons s
    | some (disabled,extra) => (buttons s).filter (!disabled.contains ·) ++ extra⟩

@[simp] theorem prepareButtonChanges_eq (changes : List (S × ButtonChanges A)) :
    (prepareButtonChanges buttons changes).lookup = applyButtonChanges buttons changes := by
  funext s
  simp only [prepareButtonChanges,applyButtonChanges,Std.HashMap.getElem?_map,
    firstByKey_lookup,show (fun p : S × ButtonChanges A => (p.1,p.2)) = id from rfl,List.map_id]
  cases changes.lookup s <;> simp [ButtonChanges.apply]

private def readButtons (cache : Std.HashMap S (List A)) (s : S) : List A :=
  match cache[s]? with
  | some actions => actions
  | none => buttons s

private def updateButtons (cache : Std.HashMap S (List A))
    (changes : List (S × ButtonChanges A)) : Std.HashMap S (List A) :=
  let edits := firstByKey Prod.fst Prod.snd changes
  let updated := edits.map fun s edit =>
    let disabled := Std.HashSet.ofList edit.disable
    (readButtons buttons cache s).filter (!disabled.contains ·) ++ edit.enable
  cache ∪ updated

/-- Apply batches in order, keeping the first edit per screen in each batch.
Compute edited lists eagerly in one map. Untouched screens use the original
lookup, so lookup depth does not grow with the number of batches. -/
@[noinline] def prepareButtonBatches (batches : List (List (S × ButtonChanges A))) :
    ButtonLayout S A :=
  let cache := batches.foldl (updateButtons buttons) ∅
  ⟨fun s => readButtons buttons cache s⟩

private theorem readButtons_update (cache : Std.HashMap S (List A))
    (changes : List (S × ButtonChanges A)) :
    readButtons buttons (updateButtons buttons cache changes) =
      applyButtonChanges (readButtons buttons cache) changes := by
  funext s
  simp only [updateButtons,readButtons,applyButtonChanges,Std.HashMap.getElem?_union,
    Std.HashMap.getElem?_map,firstByKey_lookup,
    show (fun p : S × ButtonChanges A => (p.1,p.2)) = id from rfl,List.map_id]
  cases changes.lookup s <;> simp [ButtonChanges.apply]

@[simp] theorem prepareButtonBatches_eq (batches : List (List (S × ButtonChanges A))) :
    (prepareButtonBatches buttons batches).lookup =
      batches.foldl applyButtonChanges buttons := by
  suffices ∀ cache, readButtons buttons (batches.foldl (updateButtons buttons) cache) =
      batches.foldl applyButtonChanges (readButtons buttons cache) by
    have empty : readButtons buttons ∅ = buttons := by funext s; simp [readButtons]
    simpa only [prepareButtonBatches,empty] using this ∅
  induction batches with
  | nil => intro cache; rfl
  | cons changes rest ih =>
    intro cache
    rw [List.foldl_cons,ih,readButtons_update,List.foldl_cons]

end Gamelib.Transitions
