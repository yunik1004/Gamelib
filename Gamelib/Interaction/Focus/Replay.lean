import Gamelib.Interaction.Focus.Basic
import Gamelib.Simulation.Dynamics.Reachability

/-! Project keyboard input onto game actions and prove that focus stays in scope. -/

namespace Gamelib

/-- The first rejected key and the state, focus and signals after the accepted prefix.
The first key has index zero. -/
structure FocusFailure (I S K E : Type) where
  index : Nat
  key : K
  before : Change (S × I) E
  issue : FocusIssue I
  deriving Repr

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

/-- Continue at the given input index. Supply earlier signals in reverse order.
Both success and failure return signals in emission order. -/
def replayFocusFrom (index : Nat) (current : S × I) (rev : List E) :
    List K → Except (FocusFailure I S K E) (Change (S × I) E)
  | [] => .ok ⟨current,rev.reverse⟩
  | k :: keys =>
    match p.focusStep game plan current k with
    | .error issue => .error ⟨index,k,⟨current,rev.reverse⟩,issue⟩
    | .ok out => replayFocusFrom (index+1) out.state (out.signals.reverseAux rev) keys

/-- Replay from any game state and focus, stopping at the first rejected key.
An empty recording succeeds without checking the panel or starting focus.
Use `Panel.controller` to validate the initial setup separately. -/
def replayFocus (start : S × I) (keys : List K) :=
  p.replayFocusFrom game plan 0 start [] keys

/-- Continue after a successful prefix without replaying it. The index stays
relative to the full recording and signals include both segments. A prefix
failure takes priority over the entire suffix. -/
theorem replayFocus_append (start : S × I) (first rest : List K) :
    p.replayFocus game plan start (first ++ rest) =
      (p.replayFocus game plan start first).bind fun out =>
        p.replayFocusFrom game plan first.length out.state out.signals.reverse rest := by
  have splitAt (index : Nat) (current : S × I) (rev : List E) :
      p.replayFocusFrom game plan index current rev (first ++ rest) =
        (p.replayFocusFrom game plan index current rev first).bind fun out =>
          p.replayFocusFrom game plan (index + first.length) out.state out.signals.reverse rest := by
    induction first generalizing index current rev with
    | nil => simp [replayFocusFrom,Except.bind]
    | cons k ks ih =>
      rw [List.cons_append,replayFocusFrom,replayFocusFrom]
      cases p.focusStep game plan current k with
      | error => rfl
      | ok out =>
        simp only [List.length_cons]
        rw [show index + (ks.length + 1) = index + 1 + ks.length by omega]
        exact ih _ _ _
  simpa only [replayFocus,Nat.zero_add] using splitAt 0 start []

/-- Discarding the failure details gives the same result as controller replay. -/
theorem replayFocus_controller {start : I} {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui) (keys : List K) :
    (p.replayFocus game plan (game.initial,start) keys).toOption = ui.replay keys := by
  have same (index : Nat) (current : S × I) (rev : List E) :
      (p.replayFocusFrom game plan index current rev keys).toOption =
        (System.Internal.collect ui current index rev keys).toOption := by
    induction keys generalizing current index rev with
    | nil => rfl
    | cons k ks ih =>
      rw [replayFocusFrom,System.Internal.collect,p.controller_step game plan built]
      cases p.focusStep game plan current k with
      | error => rfl
      | ok => exact ih _ _ _
  rw [replayFocus,same,System.Internal.collect_eq,System.replay,p.controller_initial game plan built]
  simp

private theorem replayFocusFrom_error_iff (index : Nat) (current : S × I) (rev : List E)
    (keys : List K) (failure : FocusFailure I S K E) :
    p.replayFocusFrom game plan index current rev keys = .error failure ↔
      ∃ pre rest, keys = pre ++ failure.key :: rest ∧ failure.index = index + pre.length ∧
        p.replayFocusFrom game plan index current rev pre = .ok failure.before ∧
        p.focusStep game plan failure.before.state failure.key = .error failure.issue := by
  induction keys generalizing index current rev with
  | nil => simp [replayFocusFrom]
  | cons k ks ih =>
    constructor
    · intro hit
      rw [replayFocusFrom] at hit
      cases step : p.focusStep game plan current k with
      | error issue =>
        simp [step] at hit
        subst failure
        exact ⟨[],ks,rfl,rfl,rfl,step⟩
      | ok out =>
        rw [step] at hit
        obtain ⟨pre,rest,path,pos,ok,bad⟩ := (ih _ _ _).mp hit
        refine ⟨k :: pre,rest,by simp [path],by simp; omega,?_,bad⟩
        rw [replayFocusFrom,step]
        exact ok
    · rintro ⟨pre,rest,path,pos,ok,bad⟩
      cases pre with
      | nil =>
        simp [replayFocusFrom] at path pos ok
        obtain ⟨rfl,rfl⟩ := path
        rw [← ok] at bad
        rw [replayFocusFrom,bad]
        dsimp only
        rw [ok,← pos]
      | cons a pre =>
        simp only [List.cons_append,List.cons.injEq] at path
        obtain ⟨rfl,path⟩ := path
        rw [replayFocusFrom] at ok ⊢
        cases step : p.focusStep game plan current k with
        | error => simp [step] at ok
        | ok out =>
          rw [step] at ok
          apply (ih _ _ _).mpr
          exact ⟨pre,rest,path,by simp at pos; omega,ok,bad⟩

/-- Exactly the preceding keys succeeded, including their ordered signals.
The rejected key is evaluated at the end of that prefix. -/
theorem replayFocus_error_iff (start : S × I) (keys : List K) (failure : FocusFailure I S K E) :
    p.replayFocus game plan start keys = .error failure ↔
      ∃ pre rest, keys = pre ++ failure.key :: rest ∧ failure.index = pre.length ∧
        p.replayFocus game plan start pre = .ok failure.before ∧
        p.focusStep game plan failure.before.state failure.key = .error failure.issue := by
  simpa only [replayFocus,Nat.zero_add] using
    p.replayFocusFrom_error_iff game plan 0 start [] keys failure

theorem focusStep_toOption_sound (s : S × I) (k : K) (out : Change (S × I) E)
    (step : (p.focusStep game plan s k).toOption = some out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ((out.state.1 = s.1 ∧ out.signals = []) ∨
      ∃ a, game.step s.1 a = some ⟨out.state.1,out.signals⟩) := by
  cases h : p.focusStep game plan s k <;> simp [h,Except.toOption] at step
  subst out
  exact p.focusStep_sound game plan h

omit [DecidableEq I] [DecidableEq K] in
/-- Project a successful run of a custom panel controller onto the underlying game.
Each accepted input must preserve focus and either run an action or leave the game unchanged. -/
theorem runFrom_focus {B : Type} (stepFn : S × I → B → Option (Change (S × I) E))
    (sound : ∀ s i out, stepFn s i = some out →
      out.state.2 ∈ p.focusScope plan out.state.1 ∧
      ((out.state.1 = s.1 ∧ out.signals = []) ∨
        ∃ a, game.step s.1 a = some ⟨out.state.1,out.signals⟩))
    (base s : S × I) (keys : List B) (out : Change (S × I) E)
    (live : s.2 ∈ p.focusScope plan s.1)
    (h : (System.mk base stepFn).runFrom s keys =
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
    cases ok : stepFn s key with
    | none => simp [ok] at h
    | some change =>
      cases tail : (System.mk base stepFn).runFrom
          change.state keys with
      | none => simp [ok,tail] at h
      | some rest =>
        simp [ok,tail] at h
        subst out
        obtain ⟨next,step⟩ := sound _ _ _ ok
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
  obtain ⟨_,live,rfl⟩ := (p.controller_eq_ok_iff game plan).mp built
  exact p.runFrom_focus game plan _ (p.focusStep_toOption_sound game plan)
    (game.initial,start) (game.initial,start) keys out live h

/-- Every reachable controller state pairs a reachable game state with live focus. -/
theorem controller_reachable {start : I} {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui)
    {x : S × I} (h : ui.Reachable x) :
    game.Reachable x.1 ∧ x.2 ∈ p.focusScope plan x.1 := by
  obtain ⟨keys,signals,run⟩ := (ui.reachable_iff_replay x).mp h
  obtain ⟨live,actions,_,replay⟩ := p.controller_replay game plan built run
  exact ⟨(game.reachable_iff_replay _).mpr ⟨actions,signals,replay⟩,live⟩

end Panel
end Gamelib
