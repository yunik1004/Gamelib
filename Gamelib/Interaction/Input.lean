import Gamelib.Core.Foundation.Types
import Gamelib.Time.Spacetime.Basic

namespace Gamelib

structure KeyChange (K : Type) where
  key : K
  down : Bool
  deriving Repr, DecidableEq

def during {T I : Type} [LE T] [DecidableLE T] (window : Interval T)
    (accept : I → Bool) (inputs : Timeline T I) : Bool :=
  inputs.any fun i => window.contains i.atTime && accept i.event

theorem during_iff {T I : Type} [LE T] [DecidableLE T] (window : Interval T)
    (accept : I → Bool) (inputs : Timeline T I) :
    during window accept inputs = true ↔
      ∃ i ∈ inputs, window.contains i.atTime ∧ accept i.event = true := by
  simp [during, List.any_eq_true]

end Gamelib
