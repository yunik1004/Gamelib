import Std.Data.HashSet
import Gamelib.Interaction.Interface
import Gamelib.Verification.Reachability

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
