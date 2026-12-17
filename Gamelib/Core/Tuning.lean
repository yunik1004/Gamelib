/-! Clamp integer stats, approach rational targets and validate tuning rows. -/

namespace Gamelib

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

end Gamelib
