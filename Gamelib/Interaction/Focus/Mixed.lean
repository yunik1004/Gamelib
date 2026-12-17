import Gamelib.Interaction.Focus.Replay

/-! Replay key presses and pointer clicks in a single recording. -/

namespace Gamelib

/-- One event in a recording that can switch input devices. -/
inductive PanelInput (K P : Type) where
  | key (k : K)
  | click (input : Input Unit P Point2)
  deriving Repr, DecidableEq

/-- Keyboard failures retain their original cause. Pointer failures identify
the front widget when present and the intended focus after a lost restore. -/
inductive MixedIssue (I : Type) where
  | key (why : FocusIssue I)
  | miss
  | disabled (widget : I)
  | outsideScope (widget : I)
  | unbound (widget : I)
  | rejected (widget : I)
  | lostFocus (widget target : I)
  deriving DecidableEq, Repr

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

/-- Keys follow the focus plan. A click activates the top widget only when enabled and
inside the current scope. Restore focus from the clicked widget. -/
def mixedStep (x : S × I) : PanelInput K P → Option (Change (S × I) E)
  | .key k => (p.focusStep game plan x k).toOption
  | .click i => do
    let w ← p.top x.1 i.value
    guard (w.enabled x.1 && plan.inScope x.1 w.id)
    let a ← w.handle i.control i.value
    let out ← game.step x.1 a
    let target := plan.restore x.1 w.id a out.state
    guard ((p.focusScope plan out.state).contains target)
    return ⟨(out.state,target),out.signals⟩

/-- Report the first failed check. A click selects only the front widget.
Check enablement before scope, then the binding, game step and restored focus. -/
def mixedStepChecked (x : S × I) : PanelInput K P → Except (MixedIssue I) (Change (S × I) E)
  | .key k => (p.focusStep game plan x k).mapError MixedIssue.key
  | .click i =>
    match p.top x.1 i.value with
    | none => .error .miss
    | some w =>
      if !w.enabled x.1 then .error (.disabled w.id)
      else if !plan.inScope x.1 w.id then .error (.outsideScope w.id)
      else match w.handle i.control i.value with
        | none => .error (.unbound w.id)
        | some a =>
          match game.step x.1 a with
          | none => .error (.rejected w.id)
          | some out =>
            let target := plan.restore x.1 w.id a out.state
            if (p.focusScope plan out.state).contains target then .ok ⟨(out.state,target),out.signals⟩
            else .error (.lostFocus w.id target)

@[simp] theorem mixedStepChecked_eq (x : S × I) (input : PanelInput K P) :
    (p.mixedStepChecked game plan x input).toOption = p.mixedStep game plan x input := by
  cases input with
  | key k => simp only [mixedStepChecked,mixedStep]; cases p.focusStep game plan x k <;> rfl
  | click i =>
    simp only [mixedStepChecked,mixedStep]
    cases p.top x.1 i.value with
    | none => rfl
    | some w =>
      cases enabled : w.enabled x.1 <;> cases scope : plan.inScope x.1 w.id <;>
        simp [enabled,scope,guard,failure] <;> try rfl
      cases action : w.handle i.control i.value with
      | none => rfl
      | some a =>
        cases step : game.step x.1 a with
        | none => simp [step]; rfl
        | some out =>
          by_cases live : plan.restore x.1 w.id a out.state ∈ p.focusScope plan out.state <;>
            simp [step,live] <;> rfl

/-- Identify the failed pointer check and all earlier checks that passed.
A lost focus diagnostic includes both the clicked widget and the unavailable destination. -/
theorem mixedStepChecked_click_error_iff (x : S × I) (i : Input Unit P Point2) (issue : MixedIssue I) :
    p.mixedStepChecked game plan x (.click i) = .error issue ↔
      match p.top x.1 i.value with
      | none => issue = .miss
      | some w =>
        match issue with
        | .key _ | .miss => False
        | .disabled id => w.id = id ∧ w.enabled x.1 = false
        | .outsideScope id => w.id = id ∧ w.enabled x.1 ∧ plan.inScope x.1 id = false
        | .unbound id => w.id = id ∧ w.enabled x.1 ∧ plan.inScope x.1 id ∧
            w.handle i.control i.value = none
        | .rejected id => w.id = id ∧ w.enabled x.1 ∧ plan.inScope x.1 id ∧
            ∃ a, w.handle i.control i.value = some a ∧ game.step x.1 a = none
        | .lostFocus id target => w.id = id ∧ w.enabled x.1 ∧ plan.inScope x.1 id ∧
            ∃ a out, w.handle i.control i.value = some a ∧ game.step x.1 a = some out ∧
              plan.restore x.1 id a out.state = target ∧ target ∉ p.focusScope plan out.state := by
  cases top : p.top x.1 i.value with
  | none => simp [mixedStepChecked,top,eq_comm]
  | some w =>
    cases issue <;> simp [mixedStepChecked,top] <;> grind

/-- A click can switch focus directly. The pointer binding, modal scope,
game step and destination focus must all permit the transition. -/
theorem mixedStep_click_iff (x : S × I) (i : Input Unit P Point2) (result : Change (S × I) E) :
    p.mixedStep game plan x (.click i) = some result ↔
      ∃ w a out, p.hit x.1 i.value = some w ∧ plan.inScope x.1 w ∧
        p.binding.resolve x.1 i = some a ∧ game.step x.1 a = some out ∧
        plan.restore x.1 w a out.state ∈ p.focusScope plan out.state ∧
        result = ⟨(out.state,plan.restore x.1 w a out.state),out.signals⟩ := by
  cases top : p.top x.1 i.value with
  | none => simp [mixedStep,hit,binding,top]
  | some w =>
    cases enabled : w.enabled x.1 <;> cases scope : plan.inScope x.1 w.id <;>
      simp [mixedStep,hit,binding,top,enabled,scope,guard,failure]
    cases action : w.handle i.control i.value with
    | none => simp
    | some a =>
      cases step : game.step x.1 a with
      | none => simp [step]
      | some out =>
        by_cases live : plan.restore x.1 w.id a out.state ∈ p.focusScope plan out.state <;>
          simp [step,live,eq_comm]

/-- Validate the panel and starting focus once. The controller accepts a
single recording of interleaved key presses and pointer clicks. -/
def mixedController (start : I) :
    Except (FocusIssue I) (System (S × I) (PanelInput K P) E) := do
  let ui ← p.controller game plan start
  return ⟨ui.initial,p.mixedStep game plan⟩

theorem mixedStep_sound (s : S × I) (i : PanelInput K P) (out : Change (S × I) E)
    (step : p.mixedStep game plan s i = some out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ((out.state.1 = s.1 ∧ out.signals = []) ∨
      ∃ a, game.step s.1 a = some ⟨out.state.1,out.signals⟩) := by
  cases i with
  | key k => exact p.focusStep_toOption_sound game plan s k out step
  | click c =>
    obtain ⟨_,a,_,_,_,_,run,live,rfl⟩ := (p.mixedStep_click_iff game plan s c out).mp step
    exact ⟨live,.inr ⟨a,run⟩⟩

/-- Every successful mixed recording ends in scope. A game replay with
at most one action per input reproduces the final state and ordered signals. -/
theorem mixedController_replay {start : I} {ui : System (S × I) (PanelInput K P) E}
    (built : p.mixedController game plan start = .ok ui)
    {inputs : List (PanelInput K P)} {out : Change (S × I) E} (h : ui.replay inputs = some out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ∃ actions, actions.length ≤ inputs.length ∧
      game.replay actions = some ⟨out.state.1,out.signals⟩ := by
  unfold mixedController controller at built
  split at built
  · contradiction
  split at built
  · rename_i live
    cases built
    exact p.runFrom_focus game plan _ (p.mixedStep_sound game plan)
      (game.initial,start) (game.initial,start) inputs out (List.contains_iff_mem.mp live) h
  · contradiction

/-- Tagging an existing key recording preserves the entire replay, including rejection. -/
theorem mixedController_keys {start : I} {keys : System (S × I) K E}
    {ui : System (S × I) (PanelInput K P) E}
    (keyboard : p.controller game plan start = .ok keys)
    (built : p.mixedController game plan start = .ok ui) (path : List K) :
    ui.replay (path.map PanelInput.key) = keys.replay path := by
  unfold mixedController at built
  rw [keyboard] at built
  cases built
  unfold controller at keyboard
  split at keyboard
  · contradiction
  split at keyboard
  · cases keyboard
    unfold System.replay
    generalize (game.initial,start) = x
    suffices ∀ s, (System.mk x (p.mixedStep game plan)).runFrom s (path.map PanelInput.key) =
        (System.mk x (fun y k => (p.focusStep game plan y k).toOption)).runFrom s path by
      exact this x
    induction path with
    | nil => intro s; rfl
    | cons k rest ih => intro s; simp only [List.map_cons,System.runFrom,mixedStep,ih]
  · contradiction

/-- Every reachable controller state pairs a reachable game state with live focus. -/
theorem mixedController_reachable {start : I} {ui : System (S × I) (PanelInput K P) E}
    (built : p.mixedController game plan start = .ok ui)
    {x : S × I} (h : ui.Reachable x) :
    game.Reachable x.1 ∧ x.2 ∈ p.focusScope plan x.1 := by
  obtain ⟨inputs,signals,run⟩ := (ui.reachable_iff_replay x).mp h
  obtain ⟨live,actions,_,replay⟩ := p.mixedController_replay game plan built run
  exact ⟨(game.reachable_iff_replay _).mpr ⟨actions,signals,replay⟩,live⟩

end Panel
end Gamelib
