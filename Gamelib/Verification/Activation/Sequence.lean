import Gamelib.Interaction.Focus.Basic
import Gamelib.Verification.SignalRoute

namespace Gamelib.Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A) (start : I)

/-- Record the actual activations. A navigation key emits no action even
when it has a secondary binding. Use the same start as the controller. -/
def actionLog : System (S × I) K A where
  initial := (game.initial,start)
  step x k := (p.focusStep game plan x k).toOption.map fun c =>
    ⟨c.state,if ((plan.moves x.1).step x.2 k).isSome then []
      else (plan.activate x.1 x.2 k).toList⟩

/-- Recording preserves rejection as well as the final game and focus state. -/
theorem actionLog_endpoint {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui) (path : List K) :
    (p.actionLog game plan start).endpoint (game.initial,start) path =
      ui.endpoint ui.initial path := by
  rw [p.controller_initial game plan built]
  generalize (game.initial,start) = x
  induction path generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rw [System.endpoint,System.endpoint,p.controller_step game plan built]
    cases step : (p.focusStep game plan x k).toOption with
    | none => simp [actionLog,step]
    | some c => simpa [actionLog,step] using ih c.state

private theorem log_step {x : S × I} {key : K} {logged : Change (S × I) A}
    (ok : (p.actionLog game plan start).step x key = some logged) :
    ∃ events, p.focusStep game plan x key = .ok ⟨logged.state,events⟩ ∧
      game.runFrom x.1 logged.signals = some ⟨logged.state.1,events⟩ := by
  obtain ⟨s,i⟩ := x
  simp only [actionLog] at ok
  by_cases live : i ∈ p.focusScope plan s
  case neg => simp [focusStep,live,Except.toOption] at ok
  cases move : (plan.moves s).step i key with
  | some j =>
    by_cases active : j ∈ p.focusScope plan s <;>
      simp [focusStep,live,move,active,Except.toOption] at ok
    subst logged
    exact ⟨[],by simp [focusStep,live,move,active],rfl⟩
  | none =>
    cases act : plan.activate s i key with
    | none => simp [focusStep,live,move,act,Except.toOption] at ok
    | some a =>
      cases step : game.step s a with
      | none => simp [focusStep,live,move,act,step,Except.toOption] at ok
      | some c =>
        by_cases target : plan.restore s i a c.state ∈ p.focusScope plan c.state <;>
          simp [focusStep,live,move,act,step,target,Except.toOption] at ok
        subst logged
        exact ⟨c.signals,by simp [focusStep,live,move,act,step,target],
          by simp [System.runFrom,step]⟩

theorem actionLog_replay {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui)
    {path : List K} {logged : Change (S × I) A}
    (run : (p.actionLog game plan start).replay path = some logged) :
    ∃ events, ui.replay path = some ⟨logged.state,events⟩ ∧
      game.replay logged.signals = some ⟨logged.state.1,events⟩ := by
  have aux (x : S × I) (ks : List K) (c : Change (S × I) A)
      (hit : (p.actionLog game plan start).runFrom x ks = some c) :
      ∃ events, ui.runFrom x ks = some ⟨c.state,events⟩ ∧
        game.runFrom x.1 c.signals = some ⟨c.state.1,events⟩ := by
    induction ks generalizing x c with
    | nil =>
      simp [System.runFrom] at hit
      subst c
      exact ⟨[],rfl,rfl⟩
    | cons k ks ih =>
      cases step : (p.actionLog game plan start).step x k with
      | none => simp [System.runFrom,step] at hit
      | some next =>
        cases tail : (p.actionLog game plan start).runFrom next.state ks with
        | none => simp [System.runFrom,step,tail] at hit
        | some last =>
          simp [System.runFrom,step,tail] at hit
          subst c
          obtain ⟨es,press,act⟩ := p.log_step game plan start step
          obtain ⟨rest,keys,acts⟩ := ih next.state last tail
          exact ⟨es ++ rest,by simp [System.runFrom,p.controller_step game plan built,press,
            Except.toOption,keys],by simp [System.run_append,act,acts]⟩
  have init := p.controller_initial game plan built
  unfold System.replay
  rw [init]
  exact aux _ path logged run

variable [BEq S] [Hashable S] [Hashable I] [DecidableEq A]

/-- Minimize the total device presses for a prescribed action sequence.
Search all focus positions after each activation. -/
def actionSequence (keys : List K) (actions : List A) (limit : Nat) :
    Except (FocusIssue I) (RouteResult K) := do
  let _ ← p.controller game plan start
  return (p.actionLog game plan start).signalRoute actions keys limit (fun _ => true)

variable [LawfulBEq S] {keys : List K} {actions : List A} {limit : Nat}

theorem actionSequence_spec {result : RouteResult K}
    (checked : p.actionSequence game plan start keys actions limit = .ok result) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧
      ∃ out, (p.actionLog game plan start).replay path = some out ∧ out.signals = actions)
      limit result := by
  unfold actionSequence at checked
  cases h : p.controller game plan start <;> rw [h] at checked
  · cases checked
  cases checked
  have spec := (p.actionLog game plan start).signalRoute_spec actions keys limit (fun _ => true)
  exact spec.transfer (by simp)

theorem actionSequence_replay {ui : System (S × I) K E} {path : List K}
    (built : p.controller game plan start = .ok ui)
    (found : p.actionSequence game plan start keys actions limit = .ok (.found path)) :
    ∃ out i, game.replay actions = some out ∧ ui.replay path = some ⟨(out.state,i),out.signals⟩ := by
  obtain ⟨⟨_,logged,run,same⟩,_,_⟩ := p.actionSequence_spec game plan start found
  obtain ⟨events,press,act⟩ := p.actionLog_replay game plan start built run
  rw [same] at act
  exact ⟨⟨logged.state.1,events⟩,logged.state.2,act,press⟩

end Gamelib.Panel
