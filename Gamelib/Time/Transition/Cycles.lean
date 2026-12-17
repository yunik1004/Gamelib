import Gamelib.Time.Transition.Grid
import Gamelib.Time.CycleIntersection
import Gamelib.Time.CycleIndices

/-! Restrict cuts to ticks shared by recurring cycles. -/

namespace Gamelib.TransitionRule

variable (rule : TransitionRule)

/-- Interpret the input as a zero-based occurrence index. The original rule
still evaluates absolute ticks, including any delay tolerance it contains. -/
def onCycle (c : Cycle) : TransitionRule := rule.onEvents c.toEventGrid

/-- Earliest passing occurrence in the inclusive tick range. Return its
absolute tick. Division skips occurrences before the range. -/
def earliestOn? (c : Cycle) (lo hi : Nat) : Option Nat :=
  rule.earliestOnEvents? c.toEventGrid lo hi

theorem earliestOn_spec (c : Cycle) (lo hi : Nat) :
    match rule.earliestOn? c lo hi with
    | none => ∀ t, lo ≤ t → t ≤ hi → c.Occurs t → ¬ rule.test t
    | some t => lo ≤ t ∧ t ≤ hi ∧ c.Occurs t ∧ rule.test t ∧
        ∀ u, lo ≤ u → u ≤ hi → c.Occurs u → rule.test u → t ≤ u := by
  have occ (t : Nat) : c.Occurs t ↔ ∃ i, c.toEventGrid.due i = t := by
    rw [c.occurs_iff]
    exact exists_congr fun _ => eq_comm
  have spec := rule.earliestOnEvents_spec c.toEventGrid lo hi
  unfold earliestOn?
  cases h : rule.earliestOnEvents? c.toEventGrid lo hi <;>
    rw [h] at spec <;> simpa only [occ] using spec

/-- Require every cycle to fire at the cut. An empty list allows every tick. -/
def earliestAligned? (cycles : List Cycle) (lo hi : Nat) :=
  (Cycle.common cycles).bind fun c => rule.earliestOn? c lo hi

theorem earliestAligned_spec (cycles : List Cycle) (lo hi : Nat) :
    match rule.earliestAligned? cycles lo hi with
    | none => ∀ t, lo ≤ t → t ≤ hi → (∀ c ∈ cycles, c.Occurs t) → ¬ rule.test t
    | some t => lo ≤ t ∧ t ≤ hi ∧ (∀ c ∈ cycles, c.Occurs t) ∧ rule.test t ∧
        ∀ u, lo ≤ u → u ≤ hi → (∀ c ∈ cycles, c.Occurs u) → rule.test u → t ≤ u := by
  unfold earliestAligned?
  cases eq : Cycle.common cycles with
  | none =>
    intro t _ _ ok
    have h := (Cycle.common_spec cycles t).mpr ok
    simp [eq] at h
  | some c =>
    have same (t : Nat) : (∀ d ∈ cycles, d.Occurs t) ↔ c.Occurs t := by
      rw [← Cycle.common_spec,eq]
      simp
    rw [Option.bind_some]
    have spec := rule.earliestOn_spec c lo hi
    cases hit : rule.earliestOn? c lo hi <;> rw [hit] at spec <;> simpa only [same] using spec

end Gamelib.TransitionRule
