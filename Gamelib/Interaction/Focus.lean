import Gamelib.Interaction.Interface
import Gamelib.Simulation.Dynamics
import Gamelib.Space.Navigation

namespace Gamelib

/-- Focus movement takes priority over activation. The restore function receives
the prior state, focused widget, accepted action and resulting game state. -/
structure FocusPlan (I S K A : Type) where
  moves : S → Transitions I K
  activate : S → I → K → Option A
  inScope : S → I → Bool := fun _ _ => true
  restore : S → I → A → S → I := fun _ id _ _ => id

inductive FocusIssue (I : Type) where
  | invalidPanel
  | unavailable (id : I)
  | blockedMove (id : I)
  | unbound
  | rejected
  | lostFocus (id : I)
  deriving DecidableEq, Repr

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

/-- Limit keyboard focus to a modal region without hiding background widgets. -/
def focusScope (s : S) := (p.focusOrder s).filter (plan.inScope s)

omit [DecidableEq I] [DecidableEq K] in
theorem mem_focusScope (s : S) (i : I) :
    i ∈ p.focusScope plan s ↔ i ∈ p.focusOrder s ∧ plan.inScope s i = true :=
  List.mem_filter

/-- Apply one key. A disabled destination still consumes the first matching move. -/
def focusStep (current : S × I) (key : K) : Except (FocusIssue I) (Change (S × I) E) :=
  let s := current.1
  let id := current.2
  let live := p.focusScope plan s
  if !live.contains id then .error (.unavailable id)
  else match (plan.moves s).step id key with
    | some target =>
      if live.contains target then .ok ⟨(s,target),[]⟩ else .error (.blockedMove target)
    | none =>
      match plan.activate s id key with
      | none => .error .unbound
      | some a =>
        match game.step s a with
        | none => .error .rejected
        | some out =>
          let target := plan.restore s id a out.state
          if (p.focusScope plan out.state).contains target then .ok ⟨(out.state,target),out.signals⟩
          else .error (.lostFocus target)

/-- Build an input system for replay and search. Invalid keys have no transition.
Use focusStep at the failing state to distinguish the causes. -/
def controller (start : I) : Except (FocusIssue I) (System (S × I) K E) :=
  if !p.valid then .error .invalidPanel
  else if (p.focusScope plan game.initial).contains start then
    .ok ⟨(game.initial,start),fun s k => (p.focusStep game plan s k).toOption⟩
  else .error (.unavailable start)

theorem focusStep_sound {current : S × I} {key : K} {out : Change (S × I) E}
    (h : p.focusStep game plan current key = .ok out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ((out.state.1 = current.1 ∧ out.signals = []) ∨
      ∃ a, game.step current.1 a = some ⟨out.state.1,out.signals⟩) := by
  unfold focusStep at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · split at h
    · rename_i live
      cases h
      exact ⟨List.contains_iff_mem.mp live,.inl ⟨rfl,rfl⟩⟩
    · contradiction
  · split at h
    · contradiction
    split at h
    · contradiction
    · rename_i accepted
      split at h
      · rename_i live
        cases h
        exact ⟨List.contains_iff_mem.mp live,.inr ⟨_,accepted⟩⟩
      · contradiction

private theorem run_keys (base s : S × I) (keys : List K) (out : Change (S × I) E)
    (live : s.2 ∈ p.focusScope plan s.1)
    (h : (System.mk base (fun x k => (p.focusStep game plan x k).toOption)).runFrom s keys =
      some out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ∃ actions, actions.length ≤ keys.length ∧
      game.runFrom s.1 actions = some ⟨out.state.1,out.signals⟩ := by
  induction keys generalizing s out with
  | nil =>
    simp [System.runFrom] at h
    subst out
    exact ⟨live,[],Nat.le_refl _,rfl⟩
  | cons key keys ih =>
    rw [System.runFrom] at h
    cases e : p.focusStep game plan s key with
    | error => simp [e,Except.toOption] at h
    | ok change =>
      have ok : (p.focusStep game plan s key).toOption = some change := by rw [e]; rfl
      cases tail : (System.mk base (fun x k => (p.focusStep game plan x k).toOption)).runFrom
          change.state keys with
      | none => simp [ok,tail] at h
      | some rest =>
        simp [ok,tail] at h
        subst out
        obtain ⟨next,step⟩ := p.focusStep_sound game plan e
        obtain ⟨final,actions,bound,run⟩ := ih change.state rest next tail
        refine ⟨final,?_⟩
        rcases step with ⟨same,quiet⟩ | ⟨a,accepted⟩
        · rw [same] at run
          exact ⟨actions,by simp; omega,by simpa [quiet] using run⟩
        · exact ⟨a::actions,by simpa using bound,by simp [System.runFrom,accepted,run]⟩

/-- Drop navigation keys from a successful replay. The remaining game actions
reach the same state with the same events, and focus ends on a live widget. -/
theorem controller_replay {start : I} {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui)
    {keys : List K} {out : Change (S × I) E} (h : ui.replay keys = some out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ∃ actions, actions.length ≤ keys.length ∧
      game.replay actions = some ⟨out.state.1,out.signals⟩ := by
  unfold controller at built
  split at built
  · contradiction
  split at built
  · rename_i live
    cases built
    exact p.run_keys game plan (game.initial,start) (game.initial,start) keys out
      (List.contains_iff_mem.mp live) h
  · contradiction

theorem controller_reachable {start : I} {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui)
    {x : S × I} (h : ui.Reachable x) :
    game.Reachable x.1 ∧ x.2 ∈ p.focusScope plan x.1 := by
  unfold controller at built
  split at built
  · contradiction
  split at built
  · rename_i live
    cases built
    induction h with
    | start => exact ⟨.start,List.contains_iff_mem.mp live⟩
    | @next s k c _ step ih =>
      change (p.focusStep game plan s k).toOption = some c at step
      cases e : p.focusStep game plan s k with
      | error => simp [e,Except.toOption] at step
      | ok out =>
        rw [e] at step
        change some out = some c at step
        cases step
        obtain ⟨active,same | action⟩ := p.focusStep_sound game plan e
        · exact ⟨same.1.symm ▸ ih.1,active⟩
        · obtain ⟨a,accepted⟩ := action
          exact ⟨.next ih.1 accepted,active⟩
  · contradiction

/-- Check the keys required at this focus, including the resulting focus after activation. -/
def requiredKeys (keys : S → I → List K) : Check (S × I) :=
  ⟨"required focus keys",fun x =>
    (keys x.1 x.2).all fun k => (p.focusStep game plan x k).toOption.isSome⟩

theorem requiredKeys_iff (keys : S → I → List K) (x : S × I) :
    (p.requiredKeys game plan keys).test x = true ↔
      ∀ k ∈ keys x.1 x.2, ∃ out, p.focusStep game plan x k = .ok out := by
  simp only [requiredKeys,List.all_eq_true]
  apply forall_congr'
  intro k
  cases p.focusStep game plan x k <;> simp [Except.toOption]

end Panel
end Gamelib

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
