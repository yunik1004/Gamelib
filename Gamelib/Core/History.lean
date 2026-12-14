import Gamelib.Core.Foundation
namespace Gamelib

variable {α : Type}

/-- The first accepted value remains fixed across retries. -/
def latch (stored : Option α) (value : α) : α := stored.getD value

theorem latch_stable (stored : Option α) (a b : α) :
    latch (some (latch stored a)) b = latch stored a := rfl

def recoverValid (valid : α → Bool) (primary backup : α) : Option α :=
  [primary, backup].find? valid

/-- Counters belong to the issuing category, independently of live entities. -/
def issueSerial [DecidableEq α] (last : α → Nat) (category : α) : Nat × (α → Nat) :=
  let serial := last category + 1
  (serial, fun c => if c = category then serial else last c)

theorem issueSerial_increases [DecidableEq α] (last : α → Nat) (c : α) :
    (issueSerial last c).1 < (issueSerial (issueSerial last c).2 c).1 := by
  simp [issueSerial]

inductive Crossing where
  | reach | exceed

def Crossing.fires (mode : Crossing) (threshold before after : Nat) : Bool :=
  match mode with
  | .reach => before < threshold && threshold ≤ after
  | .exceed => before ≤ threshold && threshold < after

/-- Integral of a piecewise constant count over (duration, count) samples. -/
def countTime (samples : List (Nat × Nat)) : Nat :=
  (samples.map fun (duration, count) => duration * count).sum

/-- Nearest-rank percentile. An empty sample or an invalid percentile has no rank. -/
def nearestRank (percent : Nat) (values : List Nat) : Option Nat :=
  if percent == 0 || percent > 100 then none
  else values.mergeSort[(percent * values.length + 99) / 100 - 1]?

end Gamelib
