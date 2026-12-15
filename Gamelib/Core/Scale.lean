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
  deriving Repr, DecidableEq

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

-- A score can itself solve a decision problem. Avoid evaluating it for
-- impossible outcomes while retaining the original table and ticket order.
private def skipZero (d : Distribution O) (score : O → Rat) : Rat :=
  let weighted := d.entries.map fun (o,n) => if n == 0 then 0 else score o * (n : Rat)
  weighted.sum / ((d.entries.map Prod.snd).sum : Rat)

@[csimp] private theorem expectation_fast : @expectation = @skipZero := by
  funext O d score
  have eq : (fun e : O × Nat => score e.1 * (e.2 : Rat)) =
      (fun e : O × Nat => if e.2 == 0 then 0 else score e.1 * (e.2 : Rat)) := by
    funext e
    by_cases h : e.2 = 0 <;> simp [h,Rat.mul_zero]
  exact congrArg (fun f => (d.entries.map f).sum / ((d.entries.map Prod.snd).sum : Rat)) eq

def probability (d : Distribution O) (test : O → Bool) :=
  d.expectation fun x => if test x then 1 else 0

end Distribution

/-- Linear interpolation with saturation at both endpoints. -/
structure Ramp where
  start : Rat
  finish : Rat
  duration : Rat
  positive : 0 < duration := by decide

def Ramp.sample (r : Ramp) (elapsed : Rat) : Rat :=
  if elapsed ≤ 0 then r.start
  else if r.duration ≤ elapsed then r.finish
  else r.start + (r.finish - r.start) * (elapsed / r.duration)

theorem Ramp.before (r : Ramp) (t : Rat) (h : t ≤ 0) : r.sample t = r.start := by
  simp [sample,h]

theorem Ramp.after (r : Ramp) (t : Rat) (h : r.duration ≤ t) : r.sample t = r.finish := by
  have positive := r.positive
  have ht : ¬ t ≤ 0 := by grind
  simp [sample,ht,h]


/-- A finite opening schedule followed by an indefinitely repeating growth rule. -/
structure Growth (Value : Type) where
  opening : List Value
  base : Value
  factor : Value

namespace Growth
variable {V : Type} [Mul V] [Pow V Nat] (g : Growth V)

/-- Index zero selects the first entry. Apply rounding separately when the design requires it. -/
def value (index : Nat) : V :=
  match g.opening[index]? with
  | some v => v
  | none => g.base * g.factor ^ (index - g.opening.length)

theorem tail (n : Nat) : g.value (g.opening.length + n) = g.base * g.factor ^ n := by
  simp [value]
end Growth
end Gamelib
