import Gamelib.Interaction.Focus.Replay

/-! Remember callers across nested dialogs and restore focus on return. -/

namespace Gamelib

/-- How an accepted action affects the stack of widgets that opened dialogs. -/
inductive FocusEffect where
  | stay
  | push
  | pop
  | clear
  deriving DecidableEq, Repr

structure FocusHistory (S I : Type) where
  screen : S
  callers : List I := []
  deriving DecidableEq, Repr, Hashable

variable {I S P K A E : Type}

def FocusEffect.update (current : I) (callers : List I) : FocusEffect → Option (List I)
  | .stay => some callers
  | .push => some (current :: callers)
  | .pop => callers.tail?
  | .clear => some []

/-- Pair each action with the activating widget. Reject a pop on an empty stack. -/
def System.withFocusHistory (game : System S A E) (effect : S → A → S → FocusEffect) :
    System (FocusHistory S I) (I × A) E where
  initial := ⟨game.initial,[]⟩
  step h input := do
    let out ← game.step h.screen input.2
    let stack ← (effect h.screen input.2 out.state).update input.1 h.callers
    return ⟨⟨out.state,stack⟩,out.signals⟩

theorem System.withFocusHistory_run (game : System S A E) (effect : S → A → S → FocusEffect)
    {s : FocusHistory S I} {inputs : List (I × A)} {out : Change (FocusHistory S I) E}
    (ok : (game.withFocusHistory effect).runFrom s inputs = some out) :
    game.runFrom s.screen (inputs.map Prod.snd) = some ⟨out.state.screen,out.signals⟩ := by
  induction inputs generalizing s out with
  | nil =>
    simp [runFrom] at ok
    subst out
    rfl
  | cons input inputs ih =>
    rw [runFrom] at ok
    cases h : (game.withFocusHistory effect).step s input with
    | none => simp [h] at ok
    | some next =>
      cases tail : (game.withFocusHistory effect).runFrom next.state inputs with
      | none => simp [h,tail] at ok
      | some rest =>
        simp [h,tail] at ok
        subst out
        have step : game.step s.screen input.2 = some ⟨next.state.screen,next.signals⟩ := by
          simp only [withFocusHistory,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
          obtain ⟨change,accepted,stack,_,rfl⟩ := h
          exact accepted
        simp [runFrom,step,ih tail]

namespace Panel
variable (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)
  (effect : S → A → S → FocusEffect)

def withFocusHistory : Panel I (FocusHistory S I) P (I × A) where
  viewport := p.viewport
  widgets := p.widgets.map fun w =>
    { id := w.id, frame := w.frame
      visible := fun h => w.visible h.screen
      enabled := fun h => w.enabled h.screen
      handle := fun k pt => (w.handle k pt).map (w.id,·) }

variable [DecidableEq I]

/-- On pop, prefer the saved caller if it still belongs to the new focus scope.
Otherwise use the plan's ordinary restoration rule. -/
def modalPlan : FocusPlan I (FocusHistory S I) K (I × A) where
  moves h := plan.moves h.screen
  inScope h := plan.inScope h.screen
  activate h i k := (plan.activate h.screen i k).map (i,·)
  restore before i input after :=
    let fallback := plan.restore before.screen i input.2 after.screen
    match effect before.screen input.2 after.screen, before.callers with
    | .pop, caller :: _ =>
      if (p.focusScope plan after.screen).contains caller then caller else fallback
    | _, _ => fallback

theorem modal_scope (h : FocusHistory S I) :
    p.withFocusHistory.focusScope (p.modalPlan plan effect) h =
      p.focusScope plan h.screen := by
  simp [focusScope,focusOrder,shown,withFocusHistory,modalPlan,List.filter_map,Function.comp_def]

variable [DecidableEq K]

/-- Inspect a single key with the same diagnostics as focusStep. -/
def modalStep (current : FocusHistory S I × I) (key : K) :=
  p.withFocusHistory.focusStep (game.withFocusHistory effect) (p.modalPlan plan effect) current key

theorem modalStep_pop {s : S} {i caller : I} {older : List I} {key : K} {a : A}
    {out : Change S E} (live : i ∈ p.focusScope plan s)
    (noMove : (plan.moves s).step i key = none)
    (activate : plan.activate s i key = some a) (accepted : game.step s a = some out)
    (pop : effect s a out.state = .pop) (available : caller ∈ p.focusScope plan out.state) :
    p.modalStep game plan effect (⟨s,caller :: older⟩,i) key =
      .ok ⟨(⟨out.state,older⟩,caller),out.signals⟩ := by
  simp only [modalStep,focusStep,modal_scope]
  simp [modalPlan,live,noMove,activate,System.withFocusHistory,accepted,pop,FocusEffect.update,
    available]

theorem modalStep_push {s : S} {i : I} {older : List I} {key : K} {a : A}
    {out : Change S E} (live : i ∈ p.focusScope plan s)
    (noMove : (plan.moves s).step i key = none)
    (activate : plan.activate s i key = some a) (accepted : game.step s a = some out)
    (push : effect s a out.state = .push)
    (available : plan.restore s i a out.state ∈ p.focusScope plan out.state) :
    p.modalStep game plan effect (⟨s,older⟩,i) key =
      .ok ⟨(⟨out.state,i :: older⟩,plan.restore s i a out.state),out.signals⟩ := by
  simp only [modalStep,focusStep,modal_scope]
  simp [modalPlan,live,noMove,activate,System.withFocusHistory,accepted,push,FocusEffect.update,
    available]

def modalController (start : I) :=
  p.withFocusHistory.controller (game.withFocusHistory effect) (p.modalPlan plan effect) start

theorem modalController_replay {start : I} {ui : System (FocusHistory S I × I) K E}
    (built : p.modalController game plan effect start = .ok ui)
    {keys : List K} {out : Change (FocusHistory S I × I) E} (ok : ui.replay keys = some out) :
    out.state.2 ∈ p.focusScope plan out.state.1.screen ∧
    ∃ actions, actions.length ≤ keys.length ∧
      game.replay actions = some ⟨out.state.1.screen,out.signals⟩ := by
  obtain ⟨live,inputs,bound,run⟩ := p.withFocusHistory.controller_replay
    (game.withFocusHistory effect) (p.modalPlan plan effect) built ok
  rw [modal_scope] at live
  exact ⟨live,inputs.map Prod.snd,by simpa using bound,game.withFocusHistory_run effect run⟩

end Panel
end Gamelib
