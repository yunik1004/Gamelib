import Gamelib.Time.EventGrid
import Gamelib.Time.Transition.Basic

/-! Search for a passing tick on an event grid, including coincident events. -/

namespace Gamelib.TransitionRule
variable (rule : TransitionRule) (g : EventGrid)

/-- Apply a tick rule at each grid index. A reset after tick t comes
after the last index due at or before t, including coincident beats. -/
def onEvents : TransitionRule where
  test i := rule.test (g.due i)
  breaks := rule.breaks.map fun t => g.firstIndex (t+1) - 1
  mono := by
    intro i j le stable
    apply rule.mono _ _ (g.due_mono le)
    intro t mem
    have := stable _ (List.mem_map.mpr ⟨t,mem,rfl⟩)
    have x := g.firstIndex_le_iff (t+1) i
    have y := g.firstIndex_le_iff (t+1) j
    omega

/-- Earliest passing playback tick in the inclusive range. -/
def earliestOnEvents? (lo hi : Nat) : Option Nat :=
  let start := g.firstIndex lo
  let stop := g.firstIndex (hi+1)
  if start < stop then ((rule.onEvents g).earliest? start (stop-1)).map g.due
  else none

theorem earliestOnEvents_spec (lo hi : Nat) :
    match rule.earliestOnEvents? g lo hi with
    | none => ∀ t, lo ≤ t → t ≤ hi → (∃ i, g.due i = t) → ¬ rule.test t
    | some t => lo ≤ t ∧ t ≤ hi ∧ (∃ i, g.due i = t) ∧ rule.test t ∧
        ∀ u, lo ≤ u → u ≤ hi → (∃ i, g.due i = u) → rule.test u → t ≤ u := by
  have bounds (i : Nat) :
      (lo ≤ g.due i ∧ g.due i ≤ hi) ↔
      (g.firstIndex lo ≤ i ∧ i < g.firstIndex (hi+1)) := by
    have := g.firstIndex_le_iff lo i
    have := g.firstIndex_le_iff (hi+1) i
    omega
  simp only [earliestOnEvents?]
  by_cases h : g.firstIndex lo < g.firstIndex (hi+1)
  · rw [ite_eq_left h]
    have spec := (rule.onEvents g).earliest_spec (g.firstIndex lo) (g.firstIndex (hi+1)-1)
    cases e : (rule.onEvents g).earliest? (g.firstIndex lo) (g.firstIndex (hi+1)-1) <;>
      rw [e] at spec
    · rintro _ l u ⟨i,rfl⟩
      have b := (bounds i).mp ⟨l,u⟩
      exact spec i b.1 (by omega)
    · rename_i i
      obtain ⟨x,y,pass,least⟩ := spec
      have b := (bounds i).mpr ⟨x,by omega⟩
      refine ⟨b.1,b.2,⟨i,rfl⟩,pass,?_⟩
      rintro _ l u ⟨j,rfl⟩ ok
      have d := (bounds j).mp ⟨l,u⟩
      exact g.due_mono (least j d.1 (by omega) ok)
  · rw [ite_eq_right h]
    rintro _ l u ⟨i,rfl⟩
    have := (bounds i).mp ⟨l,u⟩
    omega

end Gamelib.TransitionRule
