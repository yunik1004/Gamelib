import Gamelib.Core.Grouping.Hashed
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Reachability.Search
import Std.Data.HashSet
import Gamelib.Interaction.Interface

namespace Gamelib

/-- Compare the final names of controls that players need to distinguish together. -/
structure LabelPlan (S I L E : Type) where
  locales : List L
  render : S → L → I → Except E String
  normalize : L → String → String := fun _ text => text.trimAscii.toString

inductive LabelIssue (I L E : Type) where
  | noLocales
  | invalid (locale : L) (widget : I) (reason : E)
  | blank (locale : L) (widget : I)
  | collision (locale : L) (first second : I) (name : String)
  deriving Repr, DecidableEq

namespace LabelPlan
variable {S I L E K A : Type} (plan : LabelPlan S I L E)

/-- Normalize after substitution. Preserve the renderer's error when it fails. -/
def label (s : S) (locale : L) (i : I) : Except E String :=
  match plan.render s locale i with
  | .error e => .error e
  | .ok name => .ok (plan.normalize locale name)

private def scan (locale : L) : List (I × Except E String) → List (LabelIssue I L E)
  | [] => []
  | (i,result) :: rest =>
    let issues := scan locale rest
    match result with
    | .error e => .invalid locale i e :: issues
    | .ok name =>
      if name.trimAscii.isEmpty then .blank locale i :: issues
      else
        let same := rest.filter fun x => x.2.toOption == some name
        same.map (fun x => .collision locale i x.1 name) ++ issues

/-- Render once per control and locale. Report each equal nonblank pair in input order. -/
def audit (s : S) (ids : List I) : List (LabelIssue I L E) :=
  if plan.locales.isEmpty then [.noLocales]
  else plan.locales.flatMap fun l => scan l (ids.map fun i => (i,plan.label s l i))

-- Walk backwards so the bucket for a label contains only its later occurrences.
private def indexed {X : Type} (report : I → Except E String → List I → X → X) (empty : X)
    (xs : List (I × Except E String)) : Std.HashMap (Option String) (List I) × X :=
  xs.foldr (fun row acc =>
    let key := row.2.toOption
    let same := acc.1.getD key []
    (acc.1.alter key (fun prior => some (row.1 :: prior.getD [])),
      report row.1 row.2 same acc.2)) (∅,empty)

private theorem indexed_keys {X : Type} (report : I → Except E String → List I → X → X)
    (empty : X) (xs : List (I × Except E String)) :
    (indexed report empty xs).1 = groupValuesByKey (fun x => x.2.toOption) Prod.fst xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold indexed groupValuesByKey at *
    simp only [List.foldr_cons,ih]

private def collect {X : Type} (locale : L) (empty : X)
    (emit : LabelIssue I L E → X → X) (pairs : I → String → List I → X → X)
    (xs : List (I × Except E String)) : X :=
    (indexed (fun i result same tail =>
      match result with
      | .error e => emit (.invalid locale i e) tail
      | .ok name => if name.trimAscii.isEmpty then emit (.blank locale i) tail
        else pairs i name same tail) empty xs).2

private theorem indexed_spec {X : Type} (locale : L)
    (view : List (LabelIssue I L E) → X) (emit : LabelIssue I L E → X → X)
    (pairs : I → String → List I → X → X)
    (one : ∀ e tail, emit e (view tail) = view (e :: tail))
    (many : ∀ i name same tail, pairs i name same (view tail) =
      view (same.map (fun j => .collision locale i j name) ++ tail))
    (xs : List (I × Except E String)) :
    collect locale (view []) emit pairs xs = view (scan locale xs) := by
  unfold collect
  induction xs with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨i,result⟩ := row
    rw [show ∀ (r : I → Except E String → List I → X → X) (e : X),
        (indexed r e ((i,result) :: rest)).2 =
          r i result ((indexed r e rest).1.getD result.toOption []) (indexed r e rest).2
        from fun _ _ => rfl]
    rw [ih,indexed_keys,groupValuesByKey_lookup]
    cases result with
    | error e => simp [one,scan]
    | ok name =>
      cases h : name.trimAscii.isEmpty <;> simp [h,one,many,scan,Function.comp_def,Except.toOption]

private def allIssues (l : L) (xs : List (I × Except E String)) : List (LabelIssue I L E) :=
  collect l [] List.cons (fun i name same tail =>
    same.map (fun j => .collision l i j name) ++ tail) xs

private theorem allIssues_eq (l : L) (xs : List (I × Except E String)) :
    allIssues l xs = scan l xs :=
  indexed_spec l id List.cons _ (fun _ _ => rfl) (fun _ _ _ _ => rfl) xs

private def auditIndexed (s : S) (ids : List I) : List (LabelIssue I L E) :=
  if plan.locales.isEmpty then [.noLocales]
  else plan.locales.flatMap fun l => allIssues l (ids.map fun i => (i,plan.label s l i))

@[csimp] private theorem audit_fast : @audit = @auditIndexed := by
  funext S I L E plan s ids
  simp [audit,auditIndexed,allIssues_eq]

private def firstIn (l : L) (xs : List (I × Except E String)) : Option (LabelIssue I L E) :=
  collect l none (fun e _ => some e) (fun i name same tail =>
    match same with
    | [] => tail
    | j :: _ => some (.collision l i j name)) xs

private theorem firstIn_eq (l : L) (xs : List (I × Except E String)) :
    firstIn l xs = (scan l xs).head? := by
  unfold firstIn
  apply indexed_spec l List.head? _ _ (fun _ _ => rfl) _ xs
  intro i name same tail
  cases same <;> rfl

/-- The first issue in audit order. Inspect all controls in each visited locale,
stopping at the first affected locale without enumerating collision pairs. -/
def firstIssue? (s : S) (ids : List I) : Option (LabelIssue I L E) :=
  if plan.locales.isEmpty then some .noLocales
  else plan.locales.findSome? fun l => firstIn l (ids.map fun i => (i,plan.label s l i))

theorem firstIssue_eq_head (s : S) (ids : List I) :
    plan.firstIssue? s ids = (plan.audit s ids).head? := by
  unfold firstIssue? audit
  split <;> simp [firstIn_eq,List.head?_flatMap]

/-- All labels render, remain nonblank after normalization and identify one occurrence each. -/
def Valid (s : S) (ids : List I) : Prop :=
  plan.locales ≠ [] ∧ ∀ l ∈ plan.locales,
    (∀ i ∈ ids, ∃ name, plan.label s l i = .ok name ∧ name.trimAscii.isEmpty = false) ∧
    (ids.filterMap fun i => (plan.label s l i).toOption).Nodup

private theorem scan_iff (locale : L) (xs : List (I × Except E String)) :
    scan locale xs = [] ↔
      (∀ x ∈ xs, ∃ name, x.2 = .ok name ∧ name.trimAscii.isEmpty = false) ∧
      (xs.filterMap fun x => x.2.toOption).Nodup := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    obtain ⟨i,result⟩ := x
    cases result with
    | error e => simp [scan]
    | ok name =>
      cases blank : name.trimAscii.isEmpty with
      | true => simp [scan,blank]
      | false =>
        simp [scan,blank,ih,List.filter_eq_nil_iff,List.mem_filterMap,Except.toOption]
        grind

theorem audit_iff (s : S) (ids : List I) :
    plan.audit s ids = [] ↔ plan.Valid s ids := by
  simp only [audit,Valid]
  cases h : plan.locales with
  | nil => simp
  | cons l ls =>
    simp [List.flatMap_eq_nil_iff,scan_iff,List.filterMap_map,Function.comp_def]

private theorem scan_collision (s : S) (ids : List I) (l locale : L) (i j : I) (name : String) :
    .collision l i j name ∈ scan locale (ids.map fun x => (x,plan.label s locale x)) ↔
      l = locale ∧ [i,j].Sublist ids ∧ plan.label s locale i = .ok name ∧
      plan.label s locale j = .ok name ∧ name.trimAscii.isEmpty = false := by
  induction ids with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [List.map_cons,List.sublist_cons_iff]
    simp only [scan]
    cases h : plan.label s locale x with
    | error e => simp [ih,List.singleton_sublist]; grind
    | ok value =>
      cases blank : value.trimAscii.isEmpty with
      | true => simp [blank,ih,List.singleton_sublist]; grind
      | false =>
        simp [blank,ih,List.mem_map,Except.toOption]
        grind

/-- The pair occurs in the supplied order and both labels normalize to the reported name. -/
theorem collision_iff (s : S) (ids : List I) (l : L) (i j : I) (name : String) :
    .collision l i j name ∈ plan.audit s ids ↔
      l ∈ plan.locales ∧ [i,j].Sublist ids ∧ plan.label s l i = .ok name ∧
      plan.label s l j = .ok name ∧ name.trimAscii.isEmpty = false := by
  unfold audit
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty]
  · simp [List.mem_flatMap,plan.scan_collision]
    grind

private def distinct (s : S) (l : L) (seen : Std.HashSet String) : List I → Bool
  | [] => true
  | i :: ids =>
    match plan.label s l i with
    | .error _ => false
    | .ok name =>
      if name.trimAscii.isEmpty || seen.contains name then false
      else distinct s l (seen.insert name) ids

private theorem distinct_iff (s : S) (l : L) (seen : Std.HashSet String) (ids : List I) :
    plan.distinct s l seen ids ↔
      (∀ i ∈ ids, ∃ name, plan.label s l i = .ok name ∧ name.trimAscii.isEmpty = false) ∧
      (ids.filterMap fun i => (plan.label s l i).toOption).Nodup ∧
      ∀ name ∈ ids.filterMap (fun i => (plan.label s l i).toOption), name ∉ seen := by
  induction ids generalizing seen with
  | nil => simp [distinct]
  | cons i ids ih =>
    cases h : plan.label s l i with
    | error e => simp [distinct,h]
    | ok name =>
      simp [distinct,h,ih,Std.HashSet.contains_iff_mem,Std.HashSet.mem_insert,Except.toOption]
      grind

/-- Stop at the first invalid label or collision without constructing a list of pairs. -/
def passes (s : S) (ids : List I) : Bool :=
  !plan.locales.isEmpty && plan.locales.all fun l => plan.distinct s l ∅ ids

theorem passes_iff (s : S) (ids : List I) :
    plan.passes s ids ↔ plan.Valid s ids := by
  simp [passes,Valid,distinct_iff]

theorem firstIssue_eq_none_iff (s : S) (ids : List I) :
    plan.firstIssue? s ids = none ↔ plan.Valid s ids := by
  rw [firstIssue_eq_head,List.head?_eq_none_iff,audit_iff]

variable {F Event : Type} [BEq S] [Hashable S] [DecidableEq A]
  (panel : Panel I S K F) (game : System S A Event)

/-- Search for a shortest path to a screen with invalid or indistinguishable focus labels. -/
def findFailure (actions : List A) (limit : Nat) :=
  game.findRoute actions limit fun s => !plan.passes s (panel.focusOrder s)

theorem findFailure_sound [LawfulBEq S] {actions : List A} {limit : Nat}
    {result : RouteResult A} (hit : plan.findFailure panel game actions limit = result) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, game.replay path = some out ∧ plan.audit out.state (panel.focusOrder out.state) ≠ [])
      limit result := by
  have cert := game.findRoute_sound (actions := actions) (limit := limit)
    (goal := fun s => !plan.passes s (panel.focusOrder s)) hit
  apply RouteResult.Spec.transfer cert
  intro path
  simp [System.Reaches,plan.audit_iff,← plan.passes_iff]

theorem valid_reachable [LawfulBEq S] {actions : List A} {limit : Nat}
    (hit : plan.findFailure panel game actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions)
    {s : S} (reachable : game.Reachable s) :
    plan.Valid s (panel.focusOrder s) := by
  have clear := game.findRoute_unreachable (goal := fun s => !plan.passes s (panel.focusOrder s))
    hit covers reachable
  simpa [plan.passes_iff] using clear

end LabelPlan
end Gamelib
