import Gamelib.Simulation.Dynamics
import Gamelib.Time.Spacetime
namespace Gamelib

structure Input (Agent Control Value : Type) where
  actor : Agent
  control : Control
  value : Value
  deriving Repr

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
end Gamelib
