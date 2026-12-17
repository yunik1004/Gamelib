import Gamelib.Interaction.Input

namespace Gamelib.Hold

inductive Input (K : Type) where
  | key (change : KeyChange K)
  | tick
  | cancel
  deriving Repr, DecidableEq

variable {K : Type}

/-- A down event at start followed by a release at stop. -/
def press (k : K) (start stop : Nat) : Timeline Nat (Hold.Input K) :=
  [⟨start,.key ⟨k,true⟩⟩,⟨stop,.key ⟨k,false⟩⟩]

/-- Press and release a key at the same tick. -/
def tap (k : K) (t : Nat) : Timeline Nat (Hold.Input K) :=
  press k t t

end Gamelib.Hold
