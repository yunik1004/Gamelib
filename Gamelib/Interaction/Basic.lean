import Gamelib.Simulation.Dynamics
import Gamelib.Time.Spacetime
namespace Gamelib

structure Input (Agent Control Value : Type) where
  actor : Agent
  control : Control
  value : Value
  deriving Repr, DecidableEq

structure Binding (Context InputType Action : Type) where
  resolve : Context → InputType → Option Action

namespace Binding
variable {C K A S E : Type}

/-- Treat an action sequence as direct game input. -/
def direct : Binding C A A := ⟨fun _ => some⟩

/-- Resolve each input in the context of the current game state. -/
def controller (b : Binding C K A) (game : System S A E) (context : S → C) :
    System S K E where
  initial := game.initial
  step s k := (b.resolve (context s) k).bind (game.step s)

theorem direct_controller (game : System S A E) (context : S → C) :
    direct.controller game context = game := rfl

end Binding

structure Feedback (Event Output : Type) where
  accepts : Event → Bool
  emit : Event → Output

def respond {E O : Type} (rules : List (Feedback E O)) (event : E) : List O :=
  rules.filterMap fun r => if r.accepts event then some (r.emit event) else none

def during {T I : Type} [LE T] [DecidableLE T] (window : Interval T)
    (accept : I → Bool) (inputs : Timeline T I) : Bool :=
  inputs.any fun i => window.contains i.atTime && accept i.event

theorem during_iff {T I : Type} [LE T] [DecidableLE T] (window : Interval T)
    (accept : I → Bool) (inputs : Timeline T I) :
    during window accept inputs = true ↔
      ∃ i ∈ inputs, window.contains i.atTime ∧ accept i.event = true := by
  simp [during, List.any_eq_true]

namespace System
variable {S A E M F : Type} (game : System S A E) (initial : M)
  (react : M → S → A → Option (Change S E) → Change M F)

/-- Run a stateful feedback rule on every input. A rejected input leaves the
game state unchanged but can update feedback memory. Game events precede
feedback events on the same input. -/
def withFeedback : System (S × M) A (E ⊕ F) where
  initial := (game.initial,initial)
  step current a :=
    let result := game.step current.1 a
    let response := react current.2 current.1 a result
    let out := result.getD ⟨current.1,[]⟩
    some ⟨(out.state,response.state),
      out.signals.map Sum.inl ++ response.signals.map Sum.inr⟩

private def collectAccepted (s : S) (rev : List A) : List A → List A
  | [] => rev.reverse
  | a :: rest =>
    match game.step s a with
    | none => collectAccepted s rev rest
    | some c => collectAccepted c.state (a::rev) rest

/-- Drop rejected inputs while advancing the game on each accepted input. -/
def acceptedInputs (s : S) (path : List A) := game.collectAccepted s [] path

private theorem collect_eq (s : S) (rev path : List A) :
    game.collectAccepted s rev path = rev.reverse ++ game.acceptedInputs s path := by
  induction path generalizing s rev with
  | nil => simp [acceptedInputs,collectAccepted]
  | cons a rest ih =>
    unfold acceptedInputs
    rw [collectAccepted,collectAccepted]
    cases game.step s a with
    | none => exact ih s rev
    | some out =>
      simp only
      rw [ih out.state (a::rev),ih out.state [a]]
      simp

theorem acceptedInputs_cons (s : S) (a : A) (rest : List A) :
    game.acceptedInputs s (a::rest) =
      match game.step s a with
      | none => game.acceptedInputs s rest
      | some out => a :: game.acceptedInputs out.state rest := by
  unfold acceptedInputs
  rw [collectAccepted]
  cases game.step s a with
  | none => rfl
  | some out => exact game.collect_eq out.state [a] rest

private theorem projectSignals (xs : List E) (ys : List F) (tail : List (E ⊕ F)) :
    ((xs.map Sum.inl ++ ys.map Sum.inr) ++ tail).filterMap Sum.getLeft? =
      xs ++ tail.filterMap Sum.getLeft? := by
  simp [List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.getLeft?]

/-- Every input log runs to completion. Replaying just the accepted actions
reproduces the game state and the full ordered list of game events. -/
theorem withFeedback_run (s : S) (memory : M) (path : List A) :
    ∃ out, (game.withFeedback initial react).runFrom (s,memory) path = some out ∧
      game.runFrom s (game.acceptedInputs s path) =
        some ⟨out.state.1,out.signals.filterMap Sum.getLeft?⟩ := by
  induction path generalizing s memory with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons a rest ih =>
    let c := (game.step s a).getD ⟨s,[]⟩
    let r := react memory s a (game.step s a)
    obtain ⟨tail,run,original⟩ := ih c.state r.state
    refine ⟨⟨tail.state,(c.signals.map Sum.inl ++ r.signals.map Sum.inr) ++ tail.signals⟩,?_,?_⟩
    · rw [runFrom]
      have step : (game.withFeedback initial react).step (s,memory) a =
          some ⟨(c.state,r.state),c.signals.map Sum.inl ++ r.signals.map Sum.inr⟩ := rfl
      simp [step,run]
    · rw [acceptedInputs_cons,projectSignals]
      cases step : game.step s a with
      | none => simpa [c,step] using original
      | some out =>
        simp [c,step] at original
        simp [c,step,runFrom,original]

/-- A game with feedback consumes every action from the controller.
The controller reaches exactly its standalone endpoint, including failure. -/
theorem pipe_withFeedback_endpoint {U B : Type} (controller : System U B A)
    (u : U) (s : S) (memory : M) (path : List B) :
    ((controller.pipe (game.withFeedback initial react)).endpoint
      (u,s,memory) path).map Prod.fst = controller.endpoint u path := by
  rw [endpoint_eq,endpoint_eq,pipe_runFrom]
  cases controller.runFrom u path with
  | none => rfl
  | some out =>
    obtain ⟨_,run,_⟩ := game.withFeedback_run initial react s memory out.signals
    simp [run]

/-- Feedback memory neither adds nor removes reachable game states. -/
theorem withFeedback_reachable (s : S) :
    (∃ memory, (game.withFeedback initial react).Reachable (s,memory)) ↔ game.Reachable s := by
  constructor
  · rintro ⟨memory,reach⟩
    apply (game.withFeedback initial react).invariant (fun x => game.Reachable x.1)
      .start _ reach
    intro x a out prior step
    cases h : game.step x.1 a with
    | none =>
      simp [withFeedback,h] at step
      subst out
      exact prior
    | some c =>
      simp [withFeedback,h] at step
      subst out
      exact .next prior h
  · intro reach
    induction reach with
    | start => exact ⟨initial,.start⟩
    | @next x a out _ step ih =>
      obtain ⟨memory,prior⟩ := ih
      let r := react memory x a (some out)
      refine ⟨r.state,.next (a := a) (c := ⟨(out.state,r.state),
        out.signals.map Sum.inl ++ r.signals.map Sum.inr⟩) prior ?_⟩
      simp [withFeedback,step,r]

section Presentation
variable {B : Type} (showStep : M → S → A → Change S E → Change M F)
  (control : M → S → B → Change M F)

/-- Attach presentation memory and controls to a game. Game inputs (`.inl`)
can still fail. On success, game signals precede presentation signals.
A presentation input (`.inr`) always succeeds and only updates memory. -/
def withPresentation : System (S × M) (A ⊕ B) (E ⊕ F) where
  initial := (game.initial,initial)
  step current input :=
    match input with
    | .inl a => (game.step current.1 a).map fun c =>
      let r := showStep current.2 current.1 a c
      ⟨(c.state,r.state),c.signals.map Sum.inl ++ r.signals.map Sum.inr⟩
    | .inr b =>
      let r := control current.2 current.1 b
      some ⟨(current.1,r.state),r.signals.map Sum.inr⟩

/-- Erasing presentation controls, memory and signals recovers the original
run, including rejection. This holds from any saved state and memory. -/
theorem withPresentation_runFrom (s : S) (memory : M) (path : List (A ⊕ B)) :
    ((game.withPresentation initial showStep control).runFrom (s,memory) path).map
      (fun c => Change.mk c.state.1 (c.signals.filterMap Sum.getLeft?)) =
      game.runFrom s (path.filterMap Sum.getLeft?) := by
  induction path generalizing s memory with
  | nil => rfl
  | cons input rest ih =>
    let displayed := game.withPresentation initial showStep control
    cases input with
    | inl a =>
      cases h : game.step s a with
      | none => simp [runFrom,withPresentation,Sum.getLeft?,h]
      | some c =>
        let r := showStep memory s a c
        have step : displayed.step (s,memory) (.inl a) =
            some ⟨(c.state,r.state),c.signals.map Sum.inl ++ r.signals.map Sum.inr⟩ := by
          simp [displayed,withPresentation,h,r]
        rw [runFrom,step,List.filterMap_cons]
        change _ = game.runFrom s (a :: rest.filterMap Sum.getLeft?)
        rw [runFrom,h]
        simp only [Option.bind_eq_bind,Option.bind_some]
        rw [← ih c.state r.state]
        cases (game.withPresentation initial showStep control).runFrom (c.state,r.state) rest <;>
          simp [List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.getLeft?]
    | inr b =>
      let r := control memory s b
      have step : displayed.step (s,memory) (.inr b) =
          some ⟨(s,r.state),r.signals.map Sum.inr⟩ := rfl
      rw [runFrom,step,List.filterMap_cons]
      change _ = game.runFrom s (rest.filterMap Sum.getLeft?)
      rw [← ih s r.state]
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases (game.withPresentation initial showStep control).runFrom (s,r.state) rest <;>
        simp [List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.getLeft?]

/-- The game replay depends only on the game inputs in the mixed trace. -/
theorem withPresentation_replay (path : List (A ⊕ B)) :
    ((game.withPresentation initial showStep control).replay path).map
      (fun c => Change.mk c.state.1 (c.signals.filterMap Sum.getLeft?)) =
      game.replay (path.filterMap Sum.getLeft?) :=
  game.withPresentation_runFrom initial showStep control game.initial initial path

/-- Presentation controls neither unlock new game states nor hide reachable ones. -/
theorem withPresentation_reachable (s : S) :
    (∃ memory, (game.withPresentation initial showStep control).Reachable (s,memory)) ↔
      game.Reachable s := by
  constructor
  · rintro ⟨memory,reach⟩
    apply (game.withPresentation initial showStep control).invariant
      (fun x => game.Reachable x.1) .start _ reach
    intro x input out prior step
    cases input with
    | inl a =>
      obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp step
      exact .next prior h
    | inr b =>
      cases step
      exact prior
  · intro reach
    induction reach with
    | start => exact ⟨initial,.start⟩
    | @next x a c _ step ih =>
      obtain ⟨memory,prior⟩ := ih
      let r := showStep memory x a c
      refine ⟨r.state,.next (a := .inl a) (c := ⟨(c.state,r.state),
        c.signals.map Sum.inl ++ r.signals.map Sum.inr⟩) prior ?_⟩
      simp [withPresentation,step,r]

end Presentation
end System
end Gamelib
