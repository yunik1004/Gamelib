import Gamelib.Core.FirstHit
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

/-- Freeze the first state that passes the stop test, including at tick zero. -/
def absorb (stop : S → Bool) : Chain S :=
  ⟨c.states,fun s => if stop s then .certain s else c.step s⟩

theorem absorb_step (stop : S → Bool) (s : S) :
    (c.absorb stop).step s = if stop s then .certain s else c.step s := rfl

variable [DecidableEq S]

def transition (s t : S) := (c.step s).probability (· == t)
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

/-- First-hit recurrence with an inclusive deadline. This direct definition can
expand a branching tree. Use byStep to share values across paths. -/
def within (goal : S → Bool) : Nat → S → Rat
  | 0, s => if goal s then 1 else 0
  | n+1, s => if goal s then 1 else (c.step s).expectation (within goal n)

/-- Forward propagation of stopped states agrees with the backward deadline
recurrence. Neither calculation needs a complete list of states. -/
theorem within_eq_reached (goal : S → Bool) (n : Nat) (start : S) :
    c.within goal n start = FirstHit.reached c.step goal start n := by
  induction n generalizing start with
  | zero => rw [within,FirstHit.reached_zero]
  | succ n ih =>
    rw [within,FirstHit.reached_succ]
    split
    · rfl
    · exact congrArg (c.step start).expectation (funext ih)

private def tabulate (f : S → Rat) := c.states.map fun s => (s,f s)

private theorem lookup_tabulate (f : S → Rat) {s : S} (hs : s ∈ c.states) :
    ((c.tabulate f).lookup s).getD 0 = f s := by
  unfold tabulate
  generalize c.states = xs at *
  induction xs with
  | nil => simp at hs
  | cons x xs ih =>
    by_cases e : x = s
    · simp [e]
    · simp [List.lookup_cons,show (s == x) = false by simp [Ne.symm e],ih (by simpa [Ne.symm e] using hs)]

private theorem expectation_tabulate (valid : c.support.valid = true) {s : S}
    (hs : s ∈ c.states) (f : S → Rat) :
    (c.step s).expectation (fun t => ((c.tabulate f).lookup t).getD 0) =
      (c.step s).expectation f := by
  dsimp only [Distribution.expectation]
  congr 2
  apply List.map_congr_left
  rintro ⟨t,w⟩ entry
  by_cases h : w = 0
  · simp [h]
  · have mem := (c.support.valid_iff.mp valid).2 s hs t
      (List.mem_filterMap.mpr ⟨(t,w),entry,by simp [show w > 0 by omega]⟩)
    simp [c.lookup_tabulate f mem]

private def fillDeadline (start : S) (goal : S → Bool) :
    Nat → List (S × Rat) → Array Rat → Array Rat
  | 0, values, out => out.push ((values.lookup start).getD 0)
  | n+1, values, out =>
    let next := c.tabulate fun s => if goal s then 1 else
      (c.step s).expectation fun t => (values.lookup t).getD 0
    fillDeadline start goal n next (out.push ((values.lookup start).getD 0))

/-- Inclusive cumulative first-hit probabilities at steps zero through the deadline.
Once a goal is reached, later exits cannot erase that hit. -/
def byStep (start : S) (goal : S → Bool) (deadline : Nat) : Option (Array Rat) :=
  if c.support.valid && c.states.contains start then
    some (c.fillDeadline start goal deadline (c.tabulate (c.within goal 0)) #[])
  else none

private theorem fillDeadline_spec {start : S} (goal : S → Bool)
    (valid : c.support.valid = true) (mem : start ∈ c.states)
    (n i : Nat) (out : Array Rat) :
    (c.fillDeadline start goal n (c.tabulate (c.within goal i)) out).toList =
      out.toList ++ (List.range (n+1)).map (fun d => c.within goal (i+d) start) := by
  induction n generalizing i out with
  | zero => simp [fillDeadline,c.lookup_tabulate _ mem]
  | succ n ih =>
    have step : (c.tabulate fun s => if goal s then 1 else
        (c.step s).expectation fun t => ((c.tabulate (c.within goal i)).lookup t).getD 0) =
        c.tabulate (c.within goal (i+1)) := by
      apply List.map_congr_left
      intro s hs
      simp [within,c.expectation_tabulate valid hs]
    rw [fillDeadline,step,ih,List.range_succ_eq_map (n := n+1)]
    simp [c.lookup_tabulate _ mem,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

theorem byStep_iff {start : S} {goal : S → Bool} {deadline : Nat} {out : Array Rat} :
    c.byStep start goal deadline = some out ↔ c.support.valid = true ∧ start ∈ c.states ∧
      out.toList = (List.range (deadline+1)).map (fun i => c.within goal i start) := by
  unfold byStep
  split
  · rename_i h
    simp at h
    simp [h.1,h.2,← Array.toList_inj,c.fillDeadline_spec goal h.1 h.2,eq_comm]
  · rename_i h
    simp at h
    simp
    exact fun v m => (h v m).elim

theorem byStep_get {start : S} {goal : S → Bool} {deadline : Nat} {out : Array Rat}
    (h : c.byStep start goal deadline = some out) {i : Nat} (le : i ≤ deadline) :
    out[i]? = some (c.within goal i start) := by
  rw [← Array.getElem?_toList,(c.byStep_iff.mp h).2.2,List.getElem?_map,
    List.getElem?_range (by omega)]
  rfl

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
  return c.states.zip (solved.toList.map fun row => keys.zip row.toList)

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
