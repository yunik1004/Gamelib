import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Foundation.Lists
import Gamelib.Verification.FlowRoute.Audit
import Gamelib.Verification.FlowRoute.Buttons
import Gamelib.Verification.FlowRoute.Indexed
import Gamelib.Verification.FlowRoute.Search
import Gamelib.Verification.Observation.Coverage
import Gamelib.Verification.Observation.Availability
import Std.Data.HashSet

/-! Check displayed buttons against the actions available during replay. -/

namespace Gamelib.Transitions

variable {S A : Type} [DecidableEq S] [DecidableEq A] (edges : Transitions S A)

section Availability
variable (buttons : S → List A)

/-- Use the table as the source of truth. List missing actions in table order
and stale actions in button order. Repeated actions appear only once. -/
def buttonChangesAt (s : S) : ButtonChanges A :=
  let actual := edges.actionsAt s
  let shown := (buttons s).eraseDups
  ⟨actual.filter (fun a => !shown.contains a),shown.filter (fun a => !actual.contains a)⟩

theorem mem_enable (s : S) (a : A) :
    a ∈ (edges.buttonChangesAt buttons s).enable ↔
      (∃ t, edges.step s a = some t) ∧ a ∉ buttons s := by
  simp [buttonChangesAt,mem_actionsAt]

theorem mem_disable (s : S) (a : A) :
    a ∈ (edges.buttonChangesAt buttons s).disable ↔
      a ∈ buttons s ∧ edges.step s a = none := by
  simp [buttonChangesAt,mem_actionsAt]
  cases edges.step s a <;> simp

theorem buttonChangesAt_nodup (s : S) :
    (edges.buttonChangesAt buttons s).enable.Nodup ∧
      (edges.buttonChangesAt buttons s).disable.Nodup := by
  unfold buttonChangesAt actionsAt
  exact ⟨List.Nodup.sublist List.filter_sublist (eraseDups_nodup _),
    List.Nodup.sublist List.filter_sublist (eraseDups_nodup _)⟩

/-- Applying the changes enables exactly the actions that the table accepts. -/
theorem mem_apply_buttonChangesAt (s : S) (a : A) :
    a ∈ (edges.buttonChangesAt buttons s).apply (buttons s) ↔ ∃ t, edges.step s a = some t := by
  simp [ButtonChanges.apply,mem_enable,mem_disable]
  cases edges.step s a <;> simp <;> grind

/-- Any change list that restores agreement must include every reported edit. -/
theorem buttonChangesAt_minimal (s : S) (changes : ButtonChanges A)
    (correct : ∀ a, a ∈ changes.apply (buttons s) ↔ ∃ t, edges.step s a = some t) :
    (edges.buttonChangesAt buttons s).enable ⊆ changes.enable ∧
      (edges.buttonChangesAt buttons s).disable ⊆ changes.disable := by
  constructor
  · intro a h
    obtain ⟨ok,absent⟩ := (edges.mem_enable buttons s a).mp h
    simpa [ButtonChanges.apply,absent] using (correct a).mpr ok
  · intro a h
    obtain ⟨shown,denied⟩ := (edges.mem_disable buttons s a).mp h
    have bad := correct a
    simp [ButtonChanges.apply,shown,denied] at bad
    exact bad.1

/-- Report all inconsistent reachable screens, including those reached through
an action missing from the UI. The start comes first, then table mention order. -/
def buttonChanges (start : S) : List (S × ButtonChanges A) :=
  ((edges.reachableStates start).map fun s => (s,edges.buttonChangesAt buttons s)).filter
    fun row => !(row.2.enable.isEmpty && row.2.disable.isEmpty)

theorem buttonChanges_nodup (start : S) :
    ((edges.buttonChanges buttons start).map Prod.fst).Nodup := by
  unfold buttonChanges
  apply List.Nodup.sublist (List.filter_sublist.map Prod.fst)
  simpa [List.map_map,Function.comp_def] using edges.reachableStates_nodup start

/-- A screen appears exactly when a successful replay reaches it and at least
one button disagrees with the table. -/
theorem mem_buttonChanges (start s : S) (changes : ButtonChanges A) :
    (s,changes) ∈ edges.buttonChanges buttons start ↔
      (∃ path, edges.follow start path = some s) ∧ changes = edges.buttonChangesAt buttons s ∧
        ¬ (∀ a, a ∈ buttons s ↔ ∃ t, edges.step s a = some t) := by
  simp only [buttonChanges,List.mem_filter,List.mem_map,Prod.mk.injEq,edges.mem_reachableStates]
  have empty : (edges.buttonChangesAt buttons s).enable = [] ∧
      (edges.buttonChangesAt buttons s).disable = [] ↔
      ∀ a, a ∈ buttons s ↔ ∃ t, edges.step s a = some t := by
    simp only [List.eq_nil_iff_forall_not_mem,mem_enable,mem_disable,
      ← Option.isSome_iff_exists,Option.isSome_iff_ne_none]
    grind
  simp [← empty]
  grind

/-- An empty report certifies agreement for every successful input sequence. -/
theorem buttonChanges_eq_nil_iff (start : S) :
    edges.buttonChanges buttons start = [] ↔
      ∀ path s, edges.follow start path = some s →
        ∀ a, a ∈ buttons s ↔ ∃ t, edges.step s a = some t := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro empty path s run
    apply Classical.byContradiction
    intro bad
    exact empty (s,edges.buttonChangesAt buttons s)
      ((edges.mem_buttonChanges buttons start s _).mpr ⟨⟨path,run⟩,rfl,bad⟩)
  · rintro ok ⟨s,changes⟩ hit
    obtain ⟨⟨path,run⟩,_,bad⟩ := (edges.mem_buttonChanges buttons start s changes).mp hit
    exact bad (ok path s run)

/-- Applying the complete report to the original buttons clears every reachable
mismatch. No state transitions change. -/
theorem apply_buttonChanges (start : S) :
    edges.buttonChanges (applyButtonChanges buttons (edges.buttonChanges buttons start)) start =
      [] := by
  rw [buttonChanges_eq_nil_iff]
  intro path s run a
  unfold applyButtonChanges
  cases found : (edges.buttonChanges buttons start).lookup s with
  | some edit =>
    obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp found
    have hit : (s,edit) ∈ edges.buttonChanges buttons start := by simp [eq]
    rw [((edges.mem_buttonChanges buttons start s edit).mp hit).2.1]
    exact edges.mem_apply_buttonChangesAt buttons s a
  | none =>
    suffices ∀ b, b ∈ buttons s ↔ ∃ t, edges.step s b = some t from this a
    apply Classical.byContradiction
    intro bad
    have hit := (edges.mem_buttonChanges buttons start s _).mpr ⟨⟨path,run⟩,rfl,bad⟩
    simpa using List.lookup_eq_none_iff.mp found _ hit

/-- On the layout that produced the report, conversion preserves the exact
button list on every screen. -/
theorem repeatableButtonChanges_eq_apply (start : S) :
    applyButtonChanges buttons (repeatableButtonChanges (edges.buttonChanges buttons start)) =
    applyButtonChanges buttons (edges.buttonChanges buttons start) := by
  funext s
  simp only [applyButtonChanges,lookup_repeatableButtonChanges]
  cases found : (edges.buttonChanges buttons start).lookup s with
  | none => rfl
  | some edit =>
    obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp found
    have hit : (s,edit) ∈ edges.buttonChanges buttons start := by simp [eq]
    have disjoint (a : A) (ha : a ∈ buttons s) : a ∉ edit.enable := by
      rw [((edges.mem_buttonChanges buttons start s edit).mp hit).2.1,edges.mem_enable]
      exact fun h => h.2 ha
    change edit.repeatable.apply (buttons s) = edit.apply (buttons s)
    unfold ButtonChanges.apply
    apply congrArg (· ++ edit.enable)
    exact List.filter_congr fun a ha => by simp [ButtonChanges.repeatable,disjoint a ha]

/-- Try enabled buttons first, then any remaining table actions at this state.
Duplicates keep their first position. -/
def availabilityAttempts (s : S) : List A :=
  System.availabilityAttempts buttons edges.actionsAt s

theorem mem_availabilityAttempts (s : S) (a : A) :
    a ∈ edges.availabilityAttempts buttons s ↔
      a ∈ buttons s ∨ (∃ t, edges.step s a = some t) := by
  simp [availabilityAttempts,System.mem_availabilityAttempts,mem_actionsAt]

variable [Hashable S] (start : S) (limit : Nat)

/-- Find a shortest sequence ending in a button the table rejects or an accepted
table action missing from the enabled buttons. Count the last attempt. -/
def diagnoseAvailability :=
  (edges.system start).diagnoseAvailabilityBy buttons edges.actionsAt limit

/-- The diagnostic preserves the shortest path and the search status. -/
theorem diagnoseAvailability_route :
    (edges.diagnoseAvailability buttons start limit).route =
      (edges.system start).findInputIssueBy
        (System.availabilityIssue fun s a => (buttons s).contains a)
        (edges.availabilityAttempts buttons) limit :=
  (edges.system start).diagnoseAvailabilityBy_route buttons edges.actionsAt limit

/-- Exhaustive agreement applies to every action after every successful table
replay, without an enumeration of the action type or a separate coverage proof. -/
theorem availability_iff
    (clear : edges.diagnoseAvailability buttons start limit = .unreachable)
    {path : List A} {s : S} (run : edges.follow start path = some s) (a : A) :
    a ∈ buttons s ↔ ∃ t, edges.step s a = some t := by
  have seen : (edges.system start).Reachable s := by
    rw [← edges.endpoint_eq_follow start, System.endpoint_eq] at run
    obtain ⟨out,ok,rfl⟩ := Option.map_eq_some_iff.mp run
    exact (edges.system start).run_reachable .start ok
  have eq := (edges.system start).diagnoseAvailabilityBy_iff buttons edges.actionsAt limit clear
    (by
      intro t _ b c step _
      rw [mem_actionsAt]
      cases h : edges.step t b with
      | none => simp [system,h] at step
      | some u => exact ⟨u,rfl⟩) seen a
  rw [← Option.isSome_iff_exists] at eq ⊢
  simpa [system] using eq

end Availability

section Indexed
variable (buttons : S → List A) [Hashable A]

private theorem contains_keys (keys : List A) :
    (Std.HashSet.ofList keys).contains = keys.contains := by
  funext a
  simp

/-- Compare a screen with its indexed bindings. Missing actions follow table
order and stale actions follow their first appearance on screen. -/
def Index.buttonChangesAt (idx : Index S A) (buttons : S → List A) (s : S) : ButtonChanges A :=
  let actual := idx.actionsAt s
  let shown := distinctFirst (buttons s)
  let enabled := Std.HashSet.ofList actual
  let visible := Std.HashSet.ofList shown
  ⟨actual.filter (!visible.contains ·),shown.filter (!enabled.contains ·)⟩

variable [Hashable S]

@[simp] theorem index_buttonChangesAt (s : S) :
    edges.index.buttonChangesAt buttons s = edges.buttonChangesAt buttons s := by
  simp only [Index.buttonChangesAt,buttonChangesAt,index_actionsAt,distinctFirst_eq,contains_keys]

/-- Check every reachable screen, including screens behind a missing button.
Use the same table index for reachability and button lookup. -/
def buttonChangesIndexed (start : S) : List (S × ButtonChanges A) :=
  let idx := edges.index
  ((Internal.regionFrom edges idx start).map fun s => (s,idx.buttonChangesAt buttons s)).filter
    fun row => !(row.2.enable.isEmpty && row.2.disable.isEmpty)

@[simp] theorem buttonChangesIndexed_eq (start : S) :
    edges.buttonChangesIndexed buttons start = edges.buttonChanges buttons start := by
  have region : Internal.regionFrom edges edges.index start = edges.reachableStates start :=
    edges.reachableStatesIndexed_eq start
  simp only [buttonChangesIndexed,region,index_buttonChangesAt,buttonChanges]

/-- Applying the indexed report clears every reachable mismatch. -/
theorem apply_buttonChangesIndexed (start : S) :
    edges.buttonChangesIndexed
      (prepareButtonChanges buttons (edges.buttonChangesIndexed buttons start)).lookup start = [] := by
  simpa only [buttonChangesIndexed_eq,prepareButtonChanges_eq] using
    edges.apply_buttonChanges buttons start

/-- Find a shortest mismatch, counting the final attempted input in the limit. -/
def diagnoseAvailabilityIndexed (start : S) (limit : Nat) :=
  let idx := edges.index
  (idx.system start).diagnoseAvailabilityByIndexed buttons idx.actionsAt
    (start :: edges.map Edge.target) limit

@[simp] theorem diagnoseAvailabilityIndexed_eq (start : S) (limit : Nat) :
    edges.diagnoseAvailabilityIndexed buttons start limit =
      edges.diagnoseAvailability buttons start limit := by
  simp only [diagnoseAvailabilityIndexed,System.diagnoseAvailabilityByIndexed_eq,index_system,
    diagnoseAvailability,
    show edges.index.actionsAt = edges.actionsAt from funext edges.index_actionsAt]

end Indexed

end Gamelib.Transitions
