import Gamelib.Verification.Markov.Basic
import Gamelib.Core.Linear

/-! Solve the normalized balance equations and check the resulting probabilities. -/

namespace Gamelib

namespace Chain

variable {S : Type} (c : Chain S) [DecidableEq S]

private def candidate : Option (List (S × Rat)) := do
  guard (c.support.valid && !c.states.isEmpty)
  let n := c.states.length
  let rows := c.states.toArray.mapIdx fun i t =>
    if i == 0 then (Array.replicate n (1 : Rat)).push 1 else
      (c.states.toArray.map fun s => (if s == t then 1 else 0) - c.transition s t).push 0
  let solved ← Linear.solve rows
  return c.states.zipWith Prod.mk (solved.toList.map fun row => row[0]!)

def weightAt (table : List (S × Rat)) (s : S) := (table.lookup s).getD 0

/-- The unique stationary law when one exists. A periodic chain need not converge to it. -/
def stationary : Option (List (S × Rat)) :=
  c.candidate.filter fun table => c.invariantLaw (weightAt table)

theorem stationary_sound (table : List (S × Rat)) (h : c.stationary = some table) :
    c.invariantLaw (weightAt table) := by
  unfold stationary at h
  cases e : c.candidate with
  | none => simp [e] at h
  | some xs =>
    simp [e,Option.filter] at h
    exact h.2 ▸ h.1

end Chain
end Gamelib
