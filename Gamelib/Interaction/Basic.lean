import Gamelib.Time.Spacetime
namespace Gamelib

structure Input (Agent Control Value : Type) where
  actor : Agent
  control : Control
  value : Value
  deriving Repr

structure Binding (Context InputType Action : Type) where
  resolve : Context → InputType → Option Action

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
