import Gamelib.Core.Foundation.Types

namespace Gamelib

/-- Exact rates carry independent units for the numerator and denominator. -/
structure Rate (Output Input : Type) where
  value : Rat

variable {A B C : Type}

instance : DecidableEq (Rate A B)
  | ⟨a⟩, ⟨b⟩ => decidable_of_iff (a = b) (by simp)

instance : Repr (Rate A B) where
  reprPrec r _ := "{ value := " ++ repr r.value ++ " }"

def Rate.apply (r : Rate A B) (x : Quantity B Rat) : Quantity A Rat :=
  ⟨r.value * x.value⟩

def Rate.compose (r : Rate A B) (q : Rate B C) : Rate A C :=
  ⟨r.value * q.value⟩

theorem Rate.compose_apply (r : Rate A B) (q : Rate B C) (x : Quantity C Rat) :
    (r.compose q).apply x = r.apply (q.apply x) := by
  simp [compose, apply, Rat.mul_assoc]

end Gamelib
