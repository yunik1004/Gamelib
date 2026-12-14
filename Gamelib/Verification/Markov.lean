import Gamelib.Core.Linear
import Gamelib.Core.Probability
import Gamelib.Verification.Model

namespace Gamelib

structure Chain (S : Type) where
  states : List S
  step : S → Distribution S

structure Hitting where
  probability : Rat
  expectedSteps : Option Rat
  deriving DecidableEq, Repr

/-- Time to first success or entry into a region from which success is impossible. -/
structure Passage where
  probability : Rat
  decisionSteps : Rat
  onSuccess : Option Rat
  deriving DecidableEq, Repr

namespace Chain

variable {S : Type} (c : Chain S)

def support : Model S :=
  ⟨c.states,fun s => (c.step s).entries.filterMap fun (t,w) => if w > 0 then some t else none⟩

variable [DecidableEq S]

def transition (s t : S) := (c.step s).probability (· == t)
private def unitEntry (s t : S) : Rat := if s == t then 1 else 0

private def firstSystem [Hashable S] (goal : S → Bool) :
    Option (Linear.Matrix × Linear.Matrix) := do
  let live ← c.support.satisfying (.ef (.atom goal))
  let rows := c.states.toArray.map fun s =>
    let active := live.contains s && !goal s
    let row := c.states.toArray.map fun t =>
      unitEntry s t - if active then c.transition s t else 0
    (row.push (if goal s then 1 else 0)).push (if active then 1 else 0)
  return (rows, ← Linear.solve rows)

/-- Solve first-hit probability and unconditional expected steps for every starting state.
A missing expectation means a positive chance of never reaching the goal. -/
def hitting [Hashable S] (goal : S → Bool) : Option (List (S × Hitting)) := do
  let (_,solved) ← c.firstSystem goal
  return c.states.zip (solved.toList.map fun row =>
    ⟨row[0]!,if row[0]! == (1 : Rat) then some row[1]! else none⟩)

/-- Solve the success-weighted first moment before conditioning on eventual success.
Each active state contributes its success probability for the first elapsed step. -/
def passage [Hashable S] (goal : S → Bool) : Option (List (S × Passage)) := do
  let (rows,solved) ← c.firstSystem goal
  let n := rows.size
  let moments ← Linear.solve (rows.mapIdx fun i row =>
    (row.extract 0 n).push (row[n+1]! * solved[i]![0]!))
  let values := solved.mapIdx fun i row =>
    let p := row[0]!
    Passage.mk p row[1]! (if p == 0 then none else some (moments[i]![0]! / p))
  return c.states.zip values.toList

/-- Inclusive cumulative first-hit probabilities at steps zero through the deadline.
Once a goal is reached, later exits cannot erase that hit. -/
def byStep (start : S) (goal : S → Bool) (deadline : Nat) : Option (Array Rat) := do
  guard (c.support.valid && c.states.contains start)
  let mut values := c.states.map fun s => (s,if goal s then (1 : Rat) else 0)
  let mut result := #[(values.lookup start).getD 0]
  for _ in [:deadline] do
    values := c.states.map fun s => (s,if goal s then 1 else
      (c.step s).expectation fun t => (values.lookup t).getD 0)
    result := result.push ((values.lookup start).getD 0)
  return result

private def candidate : Option (List (S × Rat)) := do
  guard (c.support.valid && !c.states.isEmpty)
  let n := c.states.length
  let rows := c.states.toArray.mapIdx fun i t =>
    if i == 0 then (Array.replicate n (1 : Rat)).push 1 else
      (c.states.toArray.map fun s => unitEntry s t - c.transition s t).push 0
  let solved ← Linear.solve rows
  return c.states.zip (solved.toList.map fun row => row[0]!)

def invariantLaw (weight : S → Rat) :=
  c.support.valid && c.states.all (fun s => 0 ≤ weight s) &&
  ((c.states.map weight).sum == 1) && c.states.all fun t =>
    (c.states.map fun s => weight s * c.transition s t).sum == weight t

theorem invariantLaw_iff (w : S → Rat) :
    c.invariantLaw w ↔ c.support.valid ∧ (∀ s ∈ c.states, 0 ≤ w s) ∧
      (c.states.map w).sum = 1 ∧ ∀ t ∈ c.states,
        (c.states.map fun s => w s * c.transition s t).sum = w t := by
  simp [invariantLaw,and_assoc]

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
