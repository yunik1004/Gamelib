import Gamelib.Core.Foundation
import Gamelib.Core.Resources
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

inductive Rounding where
  | down | up

def Rounding.scale (mode : Rounding) (factor : Rat) (n : Nat) : Int :=
  let value := factor * (n : Rat)
  match mode with
  | .down => value.floor
  | .up => value.ceil

structure Scale where
  low : Int
  high : Int
  ordered : low ≤ high := by decide
  deriving Repr

def Scale.clamp (r : Scale) (v : Int) := max r.low (min r.high v)
def Scale.adjust (r : Scale) (v delta : Int) := r.clamp (v + delta)
theorem Scale.inRange (r : Scale) (v : Int) :
    r.low ≤ r.clamp v ∧ r.clamp v ≤ r.high := by
  have := r.ordered
  unfold clamp
  omega

/-- Move toward the target without overshooting in either direction. -/
def approach (value target step : Rat) : Rat :=
  if value ≤ target then min target (value + max 0 step)
  else max target (value - max 0 step)

/-- Exact tabular values, including signed decimals and rational limits. -/
structure Tuning where
  key : String
  unit : String
  minimum : Rat
  initial : Rat
  maximum : Rat
  deriving Repr

def Tuning.valid (p : Tuning) : Bool :=
  p.minimum ≤ p.initial && p.initial ≤ p.maximum

namespace Distribution
variable {O : Type}

def expectation (d : Distribution O) (score : O → Rat) : Rat :=
  let weighted := d.entries.map fun (o,n) => score o * (n : Rat)
  weighted.sum / ((d.entries.map Prod.snd).sum : Rat)

def probability (d : Distribution O) (test : O → Bool) :=
  d.expectation fun x => if test x then 1 else 0

end Distribution
end Gamelib
