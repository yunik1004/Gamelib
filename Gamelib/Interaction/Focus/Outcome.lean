import Gamelib.Interaction.Focus.Basic
import Gamelib.Interaction.Probe

namespace Gamelib

/-- Observable effect of one controller key. Both successful outcomes include
the widget that receives focus. An error can itself be the expected response. -/
inductive KeyOutcome (I A : Type) where
  | move (target : I)
  | activate (action : A) (target : I)
  | error (why : FocusIssue I)
  deriving Repr, DecidableEq

structure KeyMismatch (I K A : Type) where
  key : K
  expected : KeyOutcome I A
  actual : KeyOutcome I A
  deriving Repr, DecidableEq

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

section Observed
variable {R : Type} (observe : A → Change S E → R)

/-- Choose what to compare on activation. Include the action in the result
to distinguish bindings with identical game effects. The change contains
only this press's state and signals. -/
def keyOutcomeBy (x : S × I) (k : K) : KeyOutcome I R :=
  match p.focusStep game plan x k with
  | .error why => .error why
  | .ok out =>
    if ((plan.moves x.1).step x.2 k).isSome then .move out.state.2
    else match plan.activate x.1 x.2 k with
      | some a => .activate (observe a ⟨out.state.1,out.signals⟩) out.state.2
      | none => .error .unbound

end Observed

/-- Classify a key at the current focus. A matching move consumes the key
before activation, even when the move fails. -/
def keyOutcome (x : S × I) (k : K) : KeyOutcome I A :=
  p.keyOutcomeBy game plan (fun a _ => a) x k

/-- Movement preserves game state and emits no signals. An activation identifies
the exact action and preserves its state change and ordered signals. -/
theorem keyOutcome_sound (x : S × I) (k : K) :
    match p.keyOutcome game plan x k with
    | .error why => p.focusStep game plan x k = .error why
    | .move i => (plan.moves x.1).step x.2 k = some i ∧
        p.focusStep game plan x k = .ok ⟨(x.1,i),[]⟩
    | .activate a i => (plan.moves x.1).step x.2 k = none ∧ plan.activate x.1 x.2 k = some a ∧
        ∃ out, game.step x.1 a = some out ∧ plan.restore x.1 x.2 a out.state = i ∧
          p.focusStep game plan x k = .ok ⟨(out.state,i),out.signals⟩ := by
  by_cases live : x.2 ∈ p.focusScope plan x.1
  · cases move : (plan.moves x.1).step x.2 k with
    | some i =>
      by_cases active : i ∈ p.focusScope plan x.1 <;>
        simp [keyOutcome,keyOutcomeBy,focusStep,live,move,active]
    | none =>
      cases act : plan.activate x.1 x.2 k with
      | none => simp [keyOutcome,keyOutcomeBy,focusStep,live,move,act]
      | some a =>
        cases step : game.step x.1 a with
        | none => simp [keyOutcome,keyOutcomeBy,focusStep,live,move,act,step]
        | some c =>
          by_cases target : plan.restore x.1 x.2 a c.state ∈ p.focusScope plan c.state <;>
            simp [keyOutcome,keyOutcomeBy,focusStep,live,move,act,step,target]
  · simp [keyOutcome,keyOutcomeBy,focusStep,live]

/-- Activation requires live focus before and after the game step.
A matching move takes priority even when its destination is unavailable. -/
theorem keyOutcome_activate_iff (x : S × I) (k : K) (a : A) (i : I) :
    p.keyOutcome game plan x k = .activate a i ↔
      x.2 ∈ p.focusScope plan x.1 ∧ (plan.moves x.1).step x.2 k = none ∧
      plan.activate x.1 x.2 k = some a ∧
      ∃ out, game.step x.1 a = some out ∧ plan.restore x.1 x.2 a out.state = i ∧
        i ∈ p.focusScope plan out.state := by
  constructor
  · intro ok
    have h := p.keyOutcome_sound game plan x k
    rw [ok] at h
    obtain ⟨move,act,out,step,target,run⟩ := h
    refine ⟨?_,move,act,out,step,target,(p.focusStep_sound game plan run).1⟩
    by_cases dead : x.2 ∈ p.focusScope plan x.1
    · exact dead
    simp [focusStep,dead] at run
  · rintro ⟨live,move,act,out,step,rfl,target⟩
    simp [keyOutcome,keyOutcomeBy,focusStep,live,move,act,step,target]

section Observed
variable {R : Type} (observe : A → Change S E → R)

/-- A projected activation comes from the actual binding, game transition
and restored focus. Errors and moves retain their original meaning. -/
theorem keyOutcomeBy_sound (x : S × I) (k : K) :
    match p.keyOutcomeBy game plan observe x k with
    | .error why => p.focusStep game plan x k = .error why
    | .move i => (plan.moves x.1).step x.2 k = some i ∧
        p.focusStep game plan x k = .ok ⟨(x.1,i),[]⟩
    | .activate value i => (plan.moves x.1).step x.2 k = none ∧
        ∃ a out, plan.activate x.1 x.2 k = some a ∧ game.step x.1 a = some out ∧
          observe a out = value ∧ plan.restore x.1 x.2 a out.state = i ∧
          p.focusStep game plan x k = .ok ⟨(out.state,i),out.signals⟩ := by
  have h := p.keyOutcome_sound game plan x k
  cases result : p.keyOutcome game plan x k with
  | error why =>
    rw [result] at h
    simp [keyOutcomeBy, h]
  | move i =>
    rw [result] at h
    obtain ⟨move,step⟩ := h
    simp [keyOutcomeBy,step,move]
  | activate a i =>
    rw [result] at h
    obtain ⟨move,act,out,step,target,run⟩ := h
    simp only [keyOutcomeBy,run,move,Option.isSome_none,act,Bool.false_eq_true,↓reduceIte]
    exact ⟨trivial,a,out,rfl,step,rfl,target,rfl⟩

variable [DecidableEq R] (expected : S → I → List (K × KeyOutcome I R))

/-- Compare each expectation at the same position. Report the first projected mismatch
in list order, including conflicting expectations for the same key. -/
def firstKeyMismatchBy (x : S × I) : Option (KeyMismatch I K R) :=
  Probe.firstMismatch (p.keyOutcomeBy game plan observe x) KeyMismatch.mk (expected x.1 x.2)

theorem firstKeyMismatchBy_eq_none (x : S × I) :
    p.firstKeyMismatchBy game plan observe expected x = none ↔
      ∀ k want, (k,want) ∈ expected x.1 x.2 → p.keyOutcomeBy game plan observe x k = want := by
  exact Probe.firstMismatch_eq_none (p.keyOutcomeBy game plan observe x) KeyMismatch.mk (expected x.1 x.2)

theorem firstKeyMismatchBy_spec {x : S × I} {mismatch : KeyMismatch I K R}
    (hit : p.firstKeyMismatchBy game plan observe expected x = some mismatch) :
    mismatch.actual = p.keyOutcomeBy game plan observe x mismatch.key ∧
    mismatch.actual ≠ mismatch.expected ∧
    ∃ prior rest, expected x.1 x.2 = prior ++ (mismatch.key,mismatch.expected) :: rest ∧
      ∀ k want, (k,want) ∈ prior → p.keyOutcomeBy game plan observe x k = want := by
  obtain ⟨k,want,ne,rfl,rest⟩ :=
    (Probe.firstMismatch_eq_some_iff (p.keyOutcomeBy game plan observe x) KeyMismatch.mk (expected x.1 x.2) _).mp hit
  exact ⟨rfl,ne,rest⟩

end Observed

variable [DecidableEq A] (expected : S → I → List (K × KeyOutcome I A))

/-- Compare each expectation at the same position. Report the first mismatch
in list order, including conflicting expectations for the same key. -/
def firstKeyMismatch (x : S × I) : Option (KeyMismatch I K A) :=
  p.firstKeyMismatchBy game plan (fun a _ => a) expected x

theorem firstKeyMismatch_eq_none (x : S × I) :
    p.firstKeyMismatch game plan expected x = none ↔
      ∀ k want, (k,want) ∈ expected x.1 x.2 → p.keyOutcome game plan x k = want :=
  p.firstKeyMismatchBy_eq_none game plan (fun a _ => a) expected x

theorem firstKeyMismatch_spec {x : S × I} {mismatch : KeyMismatch I K A}
    (hit : p.firstKeyMismatch game plan expected x = some mismatch) :
    mismatch.actual = p.keyOutcome game plan x mismatch.key ∧
    mismatch.actual ≠ mismatch.expected ∧
    ∃ prior rest, expected x.1 x.2 = prior ++ (mismatch.key,mismatch.expected) :: rest ∧
      ∀ k want, (k,want) ∈ prior → p.keyOutcome game plan x k = want :=
  p.firstKeyMismatchBy_spec game plan (fun a _ => a) expected hit

end Panel
end Gamelib
