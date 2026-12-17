import Gamelib.Time.TrackBookings.Demand
import Gamelib.Time.Pulse.Basic
import Gamelib.Time.CycleIntersection

namespace Gamelib

namespace Cycle
variable (c : Cycle)

/-- Maximum number of overlapping copies of one repeating clip. -/
def peakCopies (duration : Nat) := (duration + c.period - 1) / c.period

theorem peakCopies_bounds (duration : Nat) :
    duration ≤ c.peakCopies duration * c.period ∧
      (0 < duration → (c.peakCopies duration - 1) * c.period < duration) := by
  let n := c.peakCopies duration
  have pos := c.positive
  have lt : duration + c.period - 1 < (n+1) * c.period :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self n)
  have le : n * c.period ≤ duration + c.period - 1 := Nat.div_mul_le_self _ _
  rw [Nat.succ_mul] at lt
  change duration ≤ n * c.period ∧ (0 < duration → (n - 1) * c.period < duration)
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem activeCopies_le_peakCopies (duration t : Nat) : c.activeCopies duration t ≤ c.peakCopies duration := by
  let e := {c with first := c.first + duration}
  have high := (c.peakCopies_bounds duration).1
  have last := e.lt_count (e.count t) t
  have next := c.lt_count (e.count t + c.peakCopies duration) t
  unfold due at last next
  change _ ↔ c.first + duration + e.count t * c.period ≤ t at last
  rw [Nat.add_mul] at next
  rw [activeCopies_eq_count_sub]
  change c.count t - e.count t ≤ _
  omega

/-- Repeated starts after enough earlier copies have accumulated to
reach the maximum. Other ticks may reach the same maximum. -/
def peakStarts (duration : Nat) : Cycle :=
  {c with first := c.due (c.peakCopies duration - 1)}

/-- Ticks at which this clip has its maximum number of active copies.
A silent track always attains its maximum of zero. -/
def peakPulse (duration : Nat) : Pulse :=
  if duration = 0 then ⟨⟨0,1,by decide⟩,1⟩
  else ⟨c.peakStarts duration,duration - (c.peakCopies duration - 1) * c.period⟩

theorem activeCopies_eq_peakCopies_iff (duration t : Nat) :
    c.activeCopies duration t = c.peakCopies duration ↔ (c.peakPulse duration).Active t := by
  have upper := c.activeCopies_le_peakCopies duration t
  by_cases zero : duration = 0
  · have h : c.peakCopies duration < 1 := by
      rw [peakCopies,Nat.div_lt_iff_lt_mul c.positive,Nat.one_mul]
      have := c.positive
      omega
    exact iff_of_true (by omega) (by
      simp [peakPulse,zero,Pulse.Active,due]
      exact ⟨t,by omega,by omega⟩)
  let n := c.peakCopies duration
  let e := {c with first := c.first + duration}
  have low : (n-1)*c.period < duration := (c.peakCopies_bounds duration).2 (by omega)
  have pos : 0 < n := by
    have h : duration ≤ n * c.period := (c.peakCopies_bounds duration).1
    by_cases hn : n = 0
    · rw [hn,Nat.zero_mul] at h
      omega
    omega
  simp only [peakPulse,ite_eq_right zero,Pulse.Active,peakStarts,due]
  rw [activeCopies_eq_count_sub] at upper ⊢
  change c.count t - e.count t ≤ n at upper
  change c.count t - e.count t = n ↔ ∃ i,
    c.first + (n-1)*c.period + i*c.period ≤ t ∧
    t < c.first + (n-1)*c.period + i*c.period + (duration - (n-1)*c.period)
  have bounds (i : Nat) :
      (n-1+i < c.count t ↔ c.first + ((n-1)*c.period + i*c.period) ≤ t) ∧
      (i < e.count t ↔ c.first + duration + i*c.period ≤ t) := by
    rw [c.lt_count,e.lt_count]
    simp [due,Nat.add_mul,e]
  constructor
  · intro eq
    have := bounds (e.count t)
    exact ⟨e.count t,by omega,by omega⟩
  · rintro ⟨i,lo,hi⟩
    have := bounds i
    omega

theorem activeCopies_eq_peakCopies_of_occurs {duration t : Nat} (hit : (c.peakStarts duration).Occurs t) :
    c.activeCopies duration t = c.peakCopies duration := by
  apply (c.activeCopies_eq_peakCopies_iff duration t).mpr
  by_cases zero : duration = 0
  · simp [peakPulse,zero,Pulse.Active,due]
    exact ⟨t,by omega,by omega⟩
  obtain ⟨i,rfl⟩ := ((c.peakStarts duration).occurs_iff t).mp hit
  have := (c.peakCopies_bounds duration).2 (by omega)
  simp only [peakPulse,ite_eq_right zero,Pulse.Active]
  exact ⟨i,Nat.le_refl _,by omega⟩

/-- The peak is the least budget that covers every tick, including silent clips. -/
theorem peakCopies_le_iff (duration limit : Nat) :
    c.peakCopies duration ≤ limit ↔ ∀ t, c.activeCopies duration t ≤ limit := by
  constructor
  · exact fun h t => Nat.le_trans (c.activeCopies_le_peakCopies duration t) h
  · intro h
    let start := c.peakStarts duration
    have hit : start.Occurs start.first := (start.occurs_iff _).mpr ⟨0,by simp [due]⟩
    exact (c.activeCopies_eq_peakCopies_of_occurs hit) ▸ h start.first

end Cycle
end Gamelib
