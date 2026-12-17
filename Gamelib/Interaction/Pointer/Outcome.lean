import Gamelib.Interaction.Interface
import Gamelib.Interaction.Binding
import Gamelib.Interaction.Probe

namespace Gamelib.Panel
section ClickChecks
variable {I S K A E R : Type} (p : Panel I S K A) (game : System S A E)

/-- Response at one exact coordinate. A miss includes points outside the viewport.
A disabled or unbound top widget intercepts the click. -/
inductive ClickOutcome (I A R : Type) where
  | miss
  | disabled (widget : I)
  | unbound (widget : I)
  | rejected (widget : I) (action : A)
  | activate (widget : I) (action : A) (result : R)
  deriving Repr, DecidableEq

structure ClickMismatch (I K A R : Type) where
  input : Input Unit K Point2
  expected : ClickOutcome I A R
  actual : ClickOutcome I A R
  deriving Repr, DecidableEq

variable (observe : Change S E → R)

/-- Record the top widget and action even when several widgets or actions
produce the same game change. Select the state fields or signals to compare. -/
def clickOutcome (s : S) (i : Input Unit K Point2) : ClickOutcome I A R :=
  match p.top s i.value with
  | none => .miss
  | some w =>
    if w.enabled s then
      match w.handle i.control i.value with
      | none => .unbound w.id
      | some a =>
        match game.step s a with
        | none => .rejected w.id a
        | some out => .activate w.id a (observe out)
    else .disabled w.id

/-- The hit test and binding agree with the reported widget and action.
Only an accepted click contributes a change to the controller replay. -/
theorem clickOutcome_sound (s : S) (i : Input Unit K Point2) :
    let step := (p.binding.controller game id).step s i
    match p.clickOutcome game observe s i with
    | .miss => p.top s i.value = none ∧ step = none
    | .disabled w => (p.top s i.value).map Widget.id = some w ∧
        p.hit s i.value = none ∧ step = none
    | .unbound w => p.hit s i.value = some w ∧ p.binding.resolve s i = none ∧ step = none
    | .rejected w a => p.hit s i.value = some w ∧ p.binding.resolve s i = some a ∧
        game.step s a = none ∧ step = none
    | .activate w a r => p.hit s i.value = some w ∧ p.binding.resolve s i = some a ∧
        ∃ out, game.step s a = some out ∧ step = some out ∧ observe out = r := by
  cases top : p.top s i.value with
  | none => simp [clickOutcome,Binding.controller,binding,top]
  | some w =>
    cases enabled : w.enabled s with
    | false => simp [clickOutcome,Binding.controller,binding,hit,top,enabled,guard,failure]
    | true =>
      cases handle : w.handle i.control i.value with
      | none => simp [clickOutcome,Binding.controller,binding,hit,top,enabled,guard,handle]
      | some a =>
        cases step : game.step s a <;>
          simp [clickOutcome,Binding.controller,binding,hit,top,enabled,guard,handle,step]

variable [DecidableEq I] [DecidableEq A] [DecidableEq R]
  (expected : S → List (Input Unit K Point2 × ClickOutcome I A R))

/-- Test the listed coordinates independently on the same screen, in list order. -/
def firstClickMismatch (s : S) : Option (ClickMismatch I K A R) :=
  Probe.firstMismatch (p.clickOutcome game observe s) ClickMismatch.mk (expected s)

theorem firstClickMismatch_eq_none (s : S) :
    p.firstClickMismatch game observe expected s = none ↔
      ∀ i want, (i,want) ∈ expected s → p.clickOutcome game observe s i = want := by
  exact Probe.firstMismatch_eq_none (p.clickOutcome game observe s) ClickMismatch.mk (expected s)

theorem firstClickMismatch_spec {s : S} {issue : ClickMismatch I K A R}
    (found : p.firstClickMismatch game observe expected s = some issue) :
    issue.actual = p.clickOutcome game observe s issue.input ∧
    issue.actual ≠ issue.expected ∧
    ∃ prior rest, expected s = prior ++ (issue.input,issue.expected) :: rest ∧
      ∀ i want, (i,want) ∈ prior → p.clickOutcome game observe s i = want := by
  obtain ⟨i,want,ne,rfl,rest⟩ :=
    (Probe.firstMismatch_eq_some_iff (p.clickOutcome game observe s) ClickMismatch.mk (expected s) _).mp found
  exact ⟨rfl,ne,rest⟩

end ClickChecks

variable {I S K P A E : Type} (p : Panel I S P A) (game : System S A E)

/-- Successful click outcomes depend only on the hit, binding and game step. -/
theorem clickOutcome_activate_iff {R : Type} (observe : Change S E → R)
    (s : S) (i : Input Unit P Point2) (w : I) (a : A) (r : R) :
    p.clickOutcome game observe s i = .activate w a r ↔
      p.hit s i.value = some w ∧ p.binding.resolve s i = some a ∧
      ∃ out, game.step s a = some out ∧ observe out = r := by
  cases top : p.top s i.value with
  | none => simp [clickOutcome,hit,top]
  | some widget =>
    cases enabled : widget.enabled s with
    | false => simp [clickOutcome,hit,top,enabled,guard,failure]
    | true =>
      cases action : widget.handle i.control i.value with
      | none => simp [clickOutcome,hit,binding,top,enabled,guard,action]
      | some b =>
        cases step : game.step s b <;>
          simp [clickOutcome,hit,binding,top,enabled,guard,action,step] <;> grind

end Gamelib.Panel
