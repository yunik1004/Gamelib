import Gamelib.Simulation.Dynamics

/-!
# Partial checkpoints

The game resolves each input first. A checkpoint can store part of the resulting
state or restore saved data into it. The game owns costs, eligibility and signals.
-/

namespace Gamelib

/-- Select what a checkpoint saves and how it combines with the live state on retry. -/
structure Checkpoint (S D : Type) where
  capture : S → D
  restore : S → D → S

namespace Checkpoint

inductive Mode where
  | keep
  | save
  | retry
  deriving DecidableEq, Repr

variable {S D R A E : Type}

/-- Restore the first component and retain the second, such as elapsed time. -/
def first : Checkpoint (D × R) D := ⟨Prod.fst,fun live saved => (saved,live.2)⟩

variable (cp : Checkpoint S D)

/-- Start with an immediate checkpoint of the opening state. -/
def initial (s : S) : S × D := (s,cp.capture s)

/-- Apply a checkpoint decision to the accepted step's output. -/
def apply (saved : D) (mode : Mode) (out : Change S E) : Change (S × D) E where
  state := match mode with
    | .keep => (out.state,saved)
    | .save => cp.initial out.state
    | .retry => (cp.restore out.state saved,saved)
  signals := out.signals

variable (game : System S A E) (mode : S → A → Change S E → Mode)

/-- Run the game with one replaceable checkpoint. A rejected input cannot save
or retry. The state pairs the live game state with its latest saved data. -/
def system : System (S × D) A E where
  initial := cp.initial game.initial
  step x a := (game.step x.1 a).map fun out => cp.apply x.2 (mode x.1 a out) out

theorem step_eq_none (x : S × D) (a : A) :
    (cp.system game mode).step x a = none ↔ game.step x.1 a = none := by
  simp [system]

theorem step_eq_some (x : S × D) (a : A) (result : Change (S × D) E) :
    (cp.system game mode).step x a = some result ↔
      ∃ out, game.step x.1 a = some out ∧ cp.apply x.2 (mode x.1 a out) out = result :=
  Option.map_eq_some_iff

/-- Every reachable checkpoint comes from the opening state or a successful save
at a reachable state. Ordinary inputs and retries cannot invent a checkpoint. -/
theorem saved_origin {x : S × D} (reachable : (cp.system game mode).Reachable x) :
    x.2 = cp.capture game.initial ∨
      ∃ prior a out, (cp.system game mode).Reachable prior ∧
        game.step prior.1 a = some out ∧ mode prior.1 a out = .save ∧
        x.2 = cp.capture out.state := by
  induction reachable with
  | start => exact .inl rfl
  | @next prior a result prev step ih =>
    obtain ⟨out,ok,rfl⟩ := (cp.step_eq_some game mode prior a result).mp step
    cases h : mode prior.1 a out with
    | save => exact .inr ⟨prior,a,out,prev,ok,h,rfl⟩
    | keep | retry => exact ih

/-- A retry restores the saved projection if the supplied restore function writes it exactly. -/
theorem retry_capture (writes : ∀ s saved, cp.capture (cp.restore s saved) = saved)
    (saved : D) (out : Change S E) :
    cp.capture (cp.apply saved .retry out).state.1 = saved :=
  writes _ _

/-- A record that restoration leaves untouched still reflects every accepted input,
including the input that causes a retry. The starting checkpoint may come from a saved game. -/
theorem run_record (read : S → R) (update : R → A → R)
    (keep : ∀ s saved, read (cp.restore s saved) = read s)
    (advance : ∀ s a out, game.step s a = some out → read out.state = update (read s) a)
    {x : S × D} {actions : List A} {result : Change (S × D) E}
    (run : (cp.system game mode).runFrom x actions = some result) :
    read result.state.1 = actions.foldl update (read x.1) := by
  induction actions generalizing x result with
  | nil =>
    simp [System.runFrom] at run
    subst result
    rfl
  | cons a rest ih =>
    cases step : (cp.system game mode).step x a with
    | none => simp [System.runFrom,step] at run
    | some c =>
      cases tail : (cp.system game mode).runFrom c.state rest with
      | none => simp [System.runFrom,step,tail] at run
      | some last =>
        simp [System.runFrom,step,tail] at run
        subst result
        have h : read c.state.1 = update (read x.1) a := by
          obtain ⟨out,ok,rfl⟩ := (cp.step_eq_some game mode x a c).mp step
          cases mode x.1 a out <;> simp [apply,initial,keep,advance _ _ _ ok]
        exact (ih tail).trans (congrArg (rest.foldl update) h)

end Checkpoint
end Gamelib
