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

namespace Chain

/-- Gauss-Jordan elimination on an augmented square system with one or more RHS columns. -/
private def reduce (rows : Array (Array Rat)) : Option (Array (Array Rat)) := do
  let mut a := rows
  for i in [:rows.size] do
    let mut pivot := i
    for _ in [i:rows.size] do
      if a[pivot]![i]! != 0 then break
      pivot := pivot+1
    guard (pivot < rows.size)
    a := a.swapIfInBounds i pivot
    let divisor := a[i]![i]!
    let row := a[i]!.map (· / divisor)
    a := a.set! i row
    for j in [:rows.size] do
      if i != j then
        let factor := a[j]![i]!
        if factor != 0 then
          a := a.set! j (a[j]!.mapIdx fun k v => v - factor * row[k]!)
  return a

variable {S : Type} (c : Chain S)

def support : Model S :=
  ⟨c.states,fun s => (c.step s).entries.filterMap fun (t,w) => if w > 0 then some t else none⟩

variable [DecidableEq S]

def transition (s t : S) := (c.step s).probability (· == t)
private def unitEntry (s t : S) : Rat := if s == t then 1 else 0

/-- Solve first-hit probability and unconditional expected steps for every starting state.
A missing expectation means a positive chance of never reaching the goal. -/
def hitting [Hashable S] (goal : S → Bool) : Option (List (S × Hitting)) := do
  let live ← c.support.satisfying (.ef (.atom goal))
  let n := c.states.length
  let rows := c.states.toArray.map fun s =>
    let active := live.contains s && !goal s
    let row := c.states.toArray.map fun t =>
      unitEntry s t - if active then c.transition s t else 0
    (row.push (if goal s then 1 else 0)).push (if active then 1 else 0)
  let solved ← reduce rows
  return c.states.zip (solved.toList.map fun row =>
    ⟨row[n]!,if row[n]! == (1 : Rat) then some row[n+1]! else none⟩)

private def candidate : Option (List (S × Rat)) := do
  guard (c.support.valid && !c.states.isEmpty)
  let n := c.states.length
  let rows := c.states.toArray.mapIdx fun i t =>
    if i == 0 then (Array.replicate n (1 : Rat)).push 1 else
      (c.states.toArray.map fun s => unitEntry s t - c.transition s t).push 0
  let solved ← reduce rows
  return c.states.zip (solved.toList.map fun row => row[n]!)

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
