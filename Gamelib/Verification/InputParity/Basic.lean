import Gamelib.Interaction.Focus.Basic
import Gamelib.Interaction.Focus.Outcome
import Gamelib.Interaction.Pointer.Outcome
import Gamelib.Interaction.Binding

namespace Gamelib.Panel

/-- The two probes run independently from one game state and focus position. -/
structure InputMismatch (I K P A : Type) where
  key : K
  click : Input Unit P Point2
  keyboard : KeyOutcome I A
  pointer : ClickOutcome I A Unit
  deriving Repr, DecidableEq

variable {I K P A S E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

/-- Both devices must activate the focused widget with the same action.
Focus may move after activation. Two rejected attempts fail this requirement. -/
def InputParity (x : S × I) (key : K) (click : Input Unit P Point2) : Prop :=
  ∃ a target, p.keyOutcome game plan x key = .activate a target ∧
    p.clickOutcome game (fun _ => ()) x.1 click = .activate x.2 a ()

/-- Once the key activates an action, checking the hit and binding suffices.
The same game step accepts the click. -/
theorem inputParity_iff (x : S × I) (key : K) (click : Input Unit P Point2) :
    p.InputParity game plan x key click ↔
      ∃ a target, p.keyOutcome game plan x key = .activate a target ∧
        p.hit x.1 click.value = some x.2 ∧ p.binding.resolve x.1 click = some a := by
  constructor
  · rintro ⟨a,target,hk,hp⟩
    rw [clickOutcome_activate_iff] at hp
    exact ⟨a,target,hk,hp.1,hp.2.1⟩
  · rintro ⟨a,target,hk,hit,resolve⟩
    refine ⟨a,target,hk,?_⟩
    rw [clickOutcome_activate_iff]
    obtain ⟨_,_,_,out,step,_⟩ := (p.keyOutcome_activate_iff game plan x key a target).mp hk
    exact ⟨hit,resolve,out,step,rfl⟩

/-- The two activations produce the same game state and ordered signals.
The focus plan restores focus from that game state. -/
theorem InputParity.sameChange {p : Panel I S P A} {game : System S A E}
    {plan : FocusPlan I S K A} {x : S × I} {key : K} {click : Input Unit P Point2}
    (ok : p.InputParity game plan x key click) :
    ∃ a out, plan.activate x.1 x.2 key = some a ∧ p.hit x.1 click.value = some x.2 ∧
      p.binding.resolve x.1 click = some a ∧ game.step x.1 a = some out ∧
      (p.binding.controller game id).step x.1 click = some out ∧
      p.focusStep game plan x key =
        .ok ⟨(out.state,plan.restore x.1 x.2 a out.state),out.signals⟩ := by
  obtain ⟨a,target,hk,hit,resolve⟩ := (p.inputParity_iff game plan x key click).mp ok
  have k := p.keyOutcome_sound game plan x key
  rw [hk] at k
  obtain ⟨_,act,out,step,restore,run⟩ := k
  exact ⟨a,out,act,hit,resolve,step,by simp [Binding.controller,resolve,step],by rw [restore,run]⟩

variable [DecidableEq A] (pairs : S → I → List (K × Input Unit P Point2))

/-- Return both responses when a key and click fail to activate the same focused action. -/
def compareInputs (x : S × I) (key : K) (click : Input Unit P Point2) :
    Option (InputMismatch I K P A) :=
  let keyboard := p.keyOutcome game plan x key
  let pointer := p.clickOutcome game (fun _ => ()) x.1 click
  let agree : Bool := match keyboard with
    | .activate a _ => pointer == .activate x.2 a ()
    | _ => false
  if agree then none else some ⟨key,click,keyboard,pointer⟩

theorem compareInputs_eq_none (x : S × I) (key : K) (click : Input Unit P Point2) :
    p.compareInputs game plan x key click = none ↔ p.InputParity game plan x key click := by
  cases h : p.keyOutcome game plan x key <;> simp [compareInputs,InputParity,h]

/-- A mismatch records the tested pair and both responses from the same position. -/
theorem compareInputs_eq_some_iff (x : S × I) (key : K) (click : Input Unit P Point2)
    (issue : InputMismatch I K P A) :
    p.compareInputs game plan x key click = some issue ↔
      ¬ p.InputParity game plan x key click ∧
      issue = ⟨key,click,p.keyOutcome game plan x key,p.clickOutcome game (fun _ => ()) x.1 click⟩ := by
  rw [← compareInputs_eq_none]
  cases h : p.keyOutcome game plan x key <;> simp [compareInputs,h] <;> grind

/-- Check each key and click pair from the same position in declaration order. -/
def firstInputMismatch (x : S × I) : Option (InputMismatch I K P A) :=
  (pairs x.1 x.2).findSome? fun (k,i) => p.compareInputs game plan x k i

theorem firstInputMismatch_eq_none (x : S × I) :
    p.firstInputMismatch game plan pairs x = none ↔
      ∀ k i, (k,i) ∈ pairs x.1 x.2 → p.InputParity game plan x k i := by
  simp [firstInputMismatch,List.findSome?_eq_none_iff,Prod.forall,compareInputs_eq_none]

theorem firstInputMismatch_spec {x : S × I} {issue : InputMismatch I K P A}
    (found : p.firstInputMismatch game plan pairs x = some issue) :
    issue.keyboard = p.keyOutcome game plan x issue.key ∧
    issue.pointer = p.clickOutcome game (fun _ => ()) x.1 issue.click ∧
    ¬ p.InputParity game plan x issue.key issue.click ∧
    ∃ prior rest, pairs x.1 x.2 = prior ++ (issue.key,issue.click) :: rest ∧
      ∀ k i, (k,i) ∈ prior → p.InputParity game plan x k i := by
  obtain ⟨prior,⟨k,i⟩,rest,eq,fail,passed⟩ := List.findSome?_eq_some_iff.mp found
  obtain ⟨bad,rfl⟩ := (p.compareInputs_eq_some_iff game plan x k i issue).mp fail
  exact ⟨rfl,rfl,bad,prior,rest,eq,by simpa [Prod.forall,compareInputs_eq_none] using passed⟩

end Gamelib.Panel
