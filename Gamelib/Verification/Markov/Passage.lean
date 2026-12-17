import Gamelib.Verification.Markov.Basic
import Gamelib.Core.Linear
import Gamelib.Verification.Model.CTL

/-! First-passage times and competing terminal outcomes. -/

namespace Gamelib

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

variable {S : Type} (c : Chain S) [DecidableEq S]

private def unitEntry (s t : S) : Rat := if s == t then 1 else 0

private def boundaryRows [Hashable S] (stop : S → Bool)
    (rhs : S → Bool → Array Rat) : Option Linear.Matrix := do
  let live := Std.HashSet.ofList (← c.support.satisfying (.ef (.atom stop)))
  let states := c.states.toArray
  return states.map fun s =>
    let active := live.contains s && !stop s
    let row := states.map fun t => unitEntry s t - if active then c.transition s t else 0
    row ++ rhs s active

private def firstSystem [Hashable S] (goal : S → Bool) :
    Option (Linear.Matrix × Linear.Matrix) := do
  let rows ← c.boundaryRows goal fun s active =>
    #[if goal s then 1 else 0, if active then 1 else 0]
  return (rows, ← Linear.solve rows)

/-- Solve first-hit probability and unconditional expected steps for every starting state.
A missing expectation means a positive chance of never reaching the goal. -/
def hitting [Hashable S] (goal : S → Bool) : Option (List (S × Hitting)) := do
  let (_,solved) ← c.firstSystem goal
  return c.states.zipWith Prod.mk (solved.toList.map fun row =>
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
  return c.states.zipWith Prod.mk values.toList

section Outcomes
variable {A : Type} [DecidableEq A]

/-- The first terminal label, or none for a run that never reaches a terminal. -/
abbrev Outcomes (S A : Type) := List (S × List (Option A × Rat))

def labels (finish : S → Option A) : List (Option A) :=
  none :: ((c.states.filterMap finish).eraseDups.map some)

omit [DecidableEq S] in
theorem mem_labels (finish : S → Option A) (a : A) :
    some a ∈ c.labels finish ↔ ∃ s ∈ c.states, finish s = some a := by
  simp [labels,List.mem_filterMap]

/-- Look up a probability in a first-outcome table. Unknown keys have zero mass. -/
def outcomeAt (table : Outcomes S A) (s : S) (a : Option A) : Rat :=
  ((table.lookup s).bind (·.lookup a)).getD 0

/-- At a terminal or a state with no route to any terminal the outcome is fixed.
Elsewhere each probability must equal its one-step expectation. -/
def outcomeLaw [Hashable S] (finish : S → Option A) (w : S → Option A → Rat) : Bool :=
  match c.support.satisfying (.ef (.atom (fun s => (finish s).isSome))) with
  | none => false
  | some live =>
    let keys := c.labels finish
    c.states.all fun s =>
      (keys.map (w s)).sum == 1 && keys.all fun a =>
        0 ≤ w s a && w s a ≤ 1 &&
        w s a == if (finish s).isSome || !live.contains s then
          (if finish s == a then 1 else 0)
        else (c.step s).expectation fun t => w t a

theorem outcomeLaw_iff [Hashable S] (finish : S → Option A) (w : S → Option A → Rat) :
    c.outcomeLaw finish w ↔
      ∃ live, c.support.satisfying (.ef (.atom (fun s => (finish s).isSome))) = some live ∧
        ∀ s ∈ c.states, ((c.labels finish).map (w s)).sum = 1 ∧
          ∀ a ∈ c.labels finish, 0 ≤ w s a ∧ w s a ≤ 1 ∧
            w s a = if (finish s).isSome ∨ s ∉ live then
              (if finish s = a then 1 else 0)
            else (c.step s).expectation fun t => w t a := by
  unfold outcomeLaw
  split <;> simp_all [and_assoc]

private def outcomeCandidate [Hashable S] (finish : S → Option A) : Option (Outcomes S A) := do
  let keys := c.labels finish
  let rows ← c.boundaryRows (fun s => (finish s).isSome) fun s active =>
    keys.toArray.map fun a => if !active && finish s == a then 1 else 0
  let solved ← Linear.solve rows
  return c.states.zipWith Prod.mk (solved.toList.map fun row => keys.zipWith Prod.mk row.toList)

/-- Solve all competing first outcomes together. Rows follow state order.
The first column records nontermination, followed by labels in first occurrence order. -/
def firstOutcome [Hashable S] (finish : S → Option A) : Option (Outcomes S A) :=
  (c.outcomeCandidate finish).filter fun table => c.outcomeLaw finish (outcomeAt table)

theorem firstOutcome_sound [Hashable S] {finish : S → Option A} {table : Outcomes S A}
    (h : c.firstOutcome finish = some table) :
    c.outcomeLaw finish (outcomeAt table) :=
  (Option.filter_eq_some_iff.mp h).2

theorem firstOutcome_total [Hashable S] {finish : S → Option A} {table : Outcomes S A}
    (h : c.firstOutcome finish = some table) {s : S} (hs : s ∈ c.states) :
    ((c.labels finish).map (outcomeAt table s)).sum = 1 := by
  obtain ⟨_,_,law⟩ := (c.outcomeLaw_iff _ _).mp (c.firstOutcome_sound h)
  exact (law s hs).1

theorem firstOutcome_terminal [Hashable S] {finish : S → Option A} {table : Outcomes S A}
    (h : c.firstOutcome finish = some table) {s : S} (hs : s ∈ c.states)
    {a : A} (ha : finish s = some a) : outcomeAt table s (some a) = 1 := by
  obtain ⟨_,_,law⟩ := (c.outcomeLaw_iff _ _).mp (c.firstOutcome_sound h)
  have mem := (c.mem_labels finish a).mpr ⟨s,hs,ha⟩
  simpa [ha] using ((law s hs).2 _ mem).2.2

end Outcomes

end Chain
end Gamelib
