import Gamelib.Verification.Flow
import Gamelib.Verification.Reachability
import Gamelib.Verification.Observation

/-!
# Shortest inputs through a transition table

Search the actions listed at each state in table order. The transition table resolves
duplicate actions by the first matching row, just as it does during replay.
-/

namespace Gamelib.Transitions

variable {S A : Type} [DecidableEq S] [DecidableEq A] (edges : Transitions S A)

/-- Run a transition table from a chosen state without emitting signals. -/
def system (start : S) : System S A Unit :=
  ⟨start, fun s a => (edges.step s a).map fun t => ⟨t,[]⟩⟩

/-- Distinct actions in first occurrence order at this state. -/
def actionsAt (s : S) : List A :=
  ((edges.filter (·.source == s)).map Edge.action).eraseDups

theorem mem_actionsAt (s : S) (a : A) :
    a ∈ edges.actionsAt s ↔ ∃ t, edges.step s a = some t := by
  simp only [actionsAt,List.mem_eraseDups,List.mem_map,List.mem_filter,beq_iff_eq,step]
  cases h : edges.find? (fun e => e.source == s && e.action == a) with
  | none =>
    have no := List.find?_eq_none.mp h
    simp only [Option.map_none,reduceCtorEq,exists_false,iff_false]
    rintro ⟨e,⟨he,hs⟩,ha⟩
    simpa [hs,ha] using no e he
  | some e =>
    have hit := List.find?_some h
    simp at hit
    exact iff_of_true ⟨e,⟨List.mem_of_find?_eq_some h,hit.1⟩,hit.2⟩ ⟨e.target,rfl⟩

theorem endpoint_eq_follow (start s : S) (xs : List A) :
    (edges.system start).endpoint s xs = edges.follow s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    cases h : edges.step s a <;> simp [System.endpoint,system,follow,h] at ih ⊢
    exact ih _

private theorem permitted (start s t : S) (xs : List A) (h : edges.follow s xs = some t) :
    (edges.system start).Permitted edges.actionsAt s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons a rest ih =>
    cases ha : edges.step s a with
    | none => simp [follow,ha] at h
    | some u =>
      refine ⟨(edges.mem_actionsAt s a).mpr ⟨u,ha⟩,?_⟩
      intro c hc
      simp [system,ha] at hc
      subst c
      exact ih u (by simpa [follow,ha] using h)

/-- Search for a shortest accepted trace satisfying the endpoint test within the inclusive limit. -/
def findRoute [Hashable S] (start : S) (limit : Nat) (goal : S → Bool) : RouteResult A :=
  (edges.system start).findRouteBy edges.actionsAt limit goal

theorem findRoute_sound [Hashable S] {start : S} {limit : Nat} {goal : S → Bool}
    {result : RouteResult A} (h : edges.findRoute start limit goal = result) :
    RouteResult.Spec (fun xs => ∃ t, edges.follow start xs = some t ∧ goal t = true)
      limit result := by
  apply RouteResult.Spec.transfer ((edges.system start).findRouteBy_sound
    (actions := edges.actionsAt) (goal := goal) (limit := limit) h)
  intro xs
  have link := edges.endpoint_eq_follow start start xs
  rw [System.endpoint_eq] at link
  constructor
  · rintro ⟨_,out,run,yes⟩
    refine ⟨out.state,?_,yes⟩
    change (edges.system start).runFrom start xs = some out at run
    rw [← link,run]
    rfl
  · rintro ⟨t,run,yes⟩
    refine ⟨edges.permitted start start t xs run,?_⟩
    rw [← link] at run
    obtain ⟨out,ho,eq⟩ := Option.map_eq_some_iff.mp run
    exact ⟨out,ho,eq.symm ▸ yes⟩

/-- An accepted trace whose endpoint has no continuation to any goal. -/
def Strands (start : S) (goals : List S) (xs : List A) : Prop :=
  ∃ s, edges.follow start xs = some s ∧
    ¬ ∃ ys t, t ∈ goals ∧ edges.follow s ys = some t

theorem strands_iff (start : S) (goals : List S) (xs : List A) :
    edges.Strands start goals xs ↔
      ∃ s, edges.follow start xs = some s ∧ s ∈ (edges.audit [] start goals).stranded := by
  simp only [Strands,mem_stranded,path_iff_follow]
  grind

/-- Find a shortest trace into any stranded state. The limit bounds only the trace to
the trap. Escape analysis covers all finite continuations, including the empty one. -/
def findStranded [Hashable S] (start : S) (goals : List S) (limit : Nat) : RouteResult A :=
  let traps := (edges.audit [] start goals).stranded
  if traps.isEmpty then .unreachable else edges.findRoute start limit traps.contains

theorem findStranded_sound [Hashable S] {start : S} {goals : List S} {limit : Nat}
    {result : RouteResult A} (h : edges.findStranded start goals limit = result) :
    RouteResult.Spec (edges.Strands start goals) limit result := by
  unfold findStranded at h
  dsimp only at h
  split at h
  · rename_i safe
    subst result
    intro xs
    simp [strands_iff,List.isEmpty_iff.mp safe]
  · apply RouteResult.Spec.transfer (edges.findRoute_sound h)
    intro xs
    simp [strands_iff]

section Availability
variable (buttons : S → List A)

/-- Changes to the enabled action list on one screen. -/
structure ButtonChanges (A : Type) where
  enable : List A
  disable : List A
  deriving Repr, DecidableEq

/-- Remove all occurrences of disabled actions, retaining the order and
multiplicity of the others. Append newly enabled actions in the given order. -/
def ButtonChanges.apply (changes : ButtonChanges A) (current : List A) : List A :=
  current.filter (fun a => !changes.disable.contains a) ++ changes.enable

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

/-- Apply the first edit for this screen. Leave unlisted screens unchanged. -/
def applyButtonChanges (changes : List (S × ButtonChanges A)) (s : S) : List A :=
  match changes.lookup s with
  | some edit => edit.apply (buttons s)
  | none => buttons s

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

/-- Try enabled buttons first, then any remaining table actions at this state.
Duplicates keep their first position. -/
def availabilityAttempts (s : S) : List A :=
  (buttons s ++ edges.actionsAt s).eraseDups

theorem mem_availabilityAttempts (s : S) (a : A) :
    a ∈ edges.availabilityAttempts buttons s ↔
      a ∈ buttons s ∨ (∃ t, edges.step s a = some t) := by
  simp [availabilityAttempts,mem_actionsAt]

variable [Hashable S] (start : S) (limit : Nat)

/-- Find a shortest sequence ending in a button the table rejects or an accepted
table action missing from the enabled buttons. Count the last attempt. -/
def diagnoseAvailability :=
  (edges.system start).diagnoseInputIssueBy
    (System.availabilityIssue fun s a => (buttons s).contains a)
    (edges.availabilityAttempts buttons) limit

/-- The diagnostic preserves the shortest path and the search status. -/
theorem diagnoseAvailability_route :
    (edges.diagnoseAvailability buttons start limit).route =
      (edges.system start).findInputIssueBy
        (System.availabilityIssue fun s a => (buttons s).contains a)
        (edges.availabilityAttempts buttons) limit :=
  System.diagnoseInputIssueBy_route ..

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
  have excluded := (edges.diagnoseAvailability_route buttons start limit).symm
  rw [clear] at excluded
  have eq := (edges.system start).availabilityBy_eq _ excluded (by
    intro t _ b h
    simpa [mem_availabilityAttempts,system,Option.isSome_iff_exists] using h) seen a
  simpa [system,Option.isSome_iff_exists] using Bool.eq_iff_iff.mp eq

end Availability

end Gamelib.Transitions
