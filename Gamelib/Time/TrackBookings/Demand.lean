import Gamelib.Time.Tracks

namespace Gamelib

namespace Cycle
variable (c : Cycle)

/-- Include earlier occurrences that are still playing when the window
opens. A zero-duration clip consumes no time. -/
def overlapping (duration : Nat) (w : Window) : List Nat :=
  if h : duration = 0 then []
  else c.indices ⟨w.start + 1 - duration,w.stop,by have := w.ordered; omega⟩

theorem mem_overlapping (duration : Nat) (w : Window) (i : Nat) :
    i ∈ c.overlapping duration w ↔
      max w.start (c.due i) < min w.stop (c.due i + duration) := by
  have := w.ordered
  unfold overlapping
  split
  · simp; omega
  · rw [mem_indices]
    simp [Window.active]
    omega

theorem overlapping_unique (duration : Nat) (w : Window) :
    (c.overlapping duration w).Nodup := by
  unfold overlapping
  split
  · simp
  · exact List.nodup_range'

/-- Count active copies at one tick. A clip stops contributing at its end tick. -/
def activeCopies (duration t : Nat) := c.before (t+1) - c.before (t+1-duration)

/-- Subtract all finishes through this tick from all starts through it. -/
theorem activeCopies_eq_count_sub (duration t : Nat) :
    c.activeCopies duration t = c.count t - {c with first := c.first + duration}.count t := by
  have eq : c.before (t+1-duration) = {c with first := c.first + duration}.count t := by
    have same (i : Nat) :
        i < c.before (t+1-duration) ↔ i < {c with first := c.first + duration}.count t := by
      rw [lt_before,lt_count]
      unfold due
      dsimp
      omega
    have := same (c.before (t+1-duration))
    have := same ({c with first := c.first + duration}.count t)
    omega
  rw [activeCopies,eq]
  simp [before]

/-- A one-tick playback window lists exactly the active copies. -/
theorem overlapping_length (duration t : Nat) :
    (c.overlapping duration ⟨t,t+1,by omega⟩).length = c.activeCopies duration t := by
  by_cases h : duration = 0 <;> simp [overlapping,h,indices,activeCopies]

end Cycle

namespace Cadence

variable {K I : Type} [DecidableEq K] (cycle : K → Cycle)
  (keys : List K) (bus : K → I) (duration : K → Nat)
variable [DecidableEq I] (owner : I)

/-- Count active occurrences without constructing a playback history.
The number of operations per track is independent of the clip length. -/
def demand (t : Nat) : Nat :=
  ((keys.eraseDups.filter fun k => bus k == owner).map fun k =>
    (cycle k).activeCopies (duration k) t).sum

namespace Timing

variable {K I : Type} [DecidableEq K] (timing : Timing K)
  (keys : List K) (bus : K → I) (duration : K → Nat)

variable [DecidableEq I] (owner : I)

/-- Count active occurrences without constructing a playback history.
The number of operations per track is independent of the clip length. -/
def demand (t : Nat) := Cadence.demand timing.cycle keys bus duration owner t

end Timing
end Cadence
end Gamelib
