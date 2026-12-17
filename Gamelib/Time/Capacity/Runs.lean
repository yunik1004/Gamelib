import Gamelib.Time.Capacity.Overload
import Gamelib.Time.Capacity.Peak.Window
import Gamelib.Time.Runs.Duration
import Gamelib.Time.Runs.Intersection

/-! Measure uninterrupted overloads without listing the active tasks at each change. -/

namespace Gamelib.Capacity

variable {T I : Type} [DecidableEq I] (c : Capacity T) (owner : I)
  (bookings : List (Booking I T)) (w : Window)

/-- Maximal overloads inside the half-open window, in time order. A change
of tasks leaves a run intact when demand stays above the configured limit. -/
def overloadRuns : List Window :=
  w.clipRuns (c.overloadSpans owner bookings)

theorem overloadRuns_spec :
    (c.overloadRuns owner bookings w).Pairwise (fun a b => a.stop < b.start) ∧
    ∀ t, (∃ s ∈ c.overloadRuns owner bookings w, s.active t) ↔
      w.active t ∧ c.limit < c.loadAt owner bookings t := by
  refine ⟨(w.clipRuns_spec _).1,fun t => ?_⟩
  rw [overloadRuns,(w.clipRuns_spec _).2,overloadSpans_iff]

/-- Number of ticks over the configured limit. The computation visits
booking boundaries, even when the query spans a long idle period. -/
def overloadTicks : Nat := Window.totalTicks (c.overloadRuns owner bookings w)

theorem overloadTicks_eq :
    c.overloadTicks owner bookings w =
      ((List.range' w.start (w.stop - w.start)).filter fun t =>
        c.limit < c.loadAt owner bookings t).length := by
  obtain ⟨sep,mem⟩ := c.overloadRuns_spec owner bookings w
  apply Window.totalTicks_eq _ sep
  simpa using mem

theorem overloadTicks_eq_zero :
    c.overloadTicks owner bookings w = 0 ↔ c.peakDuring owner bookings w ≤ c.limit := by
  rw [overloadTicks_eq,peakDuring_le_iff,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  simp only [List.mem_range',Window.active,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro safe t on
    exact Nat.le_of_not_gt (safe t ⟨t-w.start,by omega,by omega⟩)
  · rintro safe t ⟨i,hi,rfl⟩
    exact Nat.not_lt.mpr (safe _ ⟨by omega,by omega⟩)

theorem overloadTicks_sublist {xs ys : List (Booking I T)} (sub : xs.Sublist ys) :
    c.overloadTicks owner xs w ≤ c.overloadTicks owner ys w := by
  rw [overloadTicks_eq,overloadTicks_eq]
  generalize List.range' w.start (w.stop - w.start) = ticks
  induction ticks with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have le := c.loadAt_sublist owner sub t
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> simp_all only [List.length_cons] <;> omega

end Gamelib.Capacity
