/-! Exact interpolation over rational time and clamped fractions for tick samples. -/

namespace Gamelib

/-- Linear interpolation with saturation at both endpoints. -/
structure Ramp where
  start : Rat
  finish : Rat
  duration : Rat
  positive : 0 < duration := by decide

def Ramp.sample (r : Ramp) (elapsed : Rat) : Rat :=
  if elapsed ≤ 0 then r.start
  else if r.duration ≤ elapsed then r.finish
  else r.start + (r.finish - r.start) * (elapsed / r.duration)

theorem Ramp.before (r : Ramp) (t : Rat) (h : t ≤ 0) : r.sample t = r.start := by
  simp [sample,h]

theorem Ramp.after (r : Ramp) (t : Rat) (h : r.duration ≤ t) : r.sample t = r.finish := by
  have positive := r.positive
  have ht : ¬ t ≤ 0 := by grind
  simp [sample,ht,h]

namespace Ramp

/-- Fraction elapsed after `elapsed` ticks, clamped to the final sample.
A zero-length interval has only its starting sample, at fraction zero. -/
def fraction (duration elapsed : Nat) : Rat :=
  ((min duration elapsed : Nat) : Rat) / (max 1 duration : Nat)

@[simp] theorem fraction_start (duration : Nat) : fraction duration 0 = 0 := by
  simp [fraction,Rat.div_def]

@[simp] theorem fraction_zero_duration (elapsed : Nat) : fraction 0 elapsed = 0 := by
  simp [fraction,Rat.div_def]

theorem fraction_of_pos {duration : Nat} (positive : 0 < duration) (elapsed : Nat) :
    fraction duration elapsed = ((min elapsed duration : Nat) : Rat) / duration := by
  rw [fraction,Nat.min_comm,Nat.max_eq_right positive]

theorem fraction_of_le {duration elapsed : Nat} (positive : 0 < duration)
    (le : duration ≤ elapsed) : fraction duration elapsed = 1 := by
  rw [fraction_of_pos positive,Nat.min_eq_right le,Rat.div_def,Rat.mul_inv_cancel]
  exact Rat.ne_of_gt (Rat.natCast_pos.mpr positive)

theorem fraction_mono (duration : Nat) {i j : Nat} (le : i ≤ j) :
    fraction duration i ≤ fraction duration j := by
  unfold fraction
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))

theorem fraction_bounds (duration elapsed : Nat) :
    0 ≤ fraction duration elapsed ∧ fraction duration elapsed ≤ 1 := by
  have pos : 0 < ((max 1 duration : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  unfold fraction
  constructor
  · rw [← Rat.not_lt,Rat.div_lt_iff pos,Rat.zero_mul,Rat.not_lt]
    exact Rat.natCast_nonneg
  · rw [← Rat.not_lt,Rat.lt_div_iff pos,Rat.one_mul,Rat.not_lt]
    exact Rat.natCast_le_natCast.mpr (by omega)

theorem fraction_eq_one_iff (duration elapsed : Nat) :
    fraction duration elapsed = 1 ↔ 0 < duration ∧ duration ≤ elapsed := by
  constructor
  · intro eq
    have le : 1 ≤ fraction duration elapsed := eq ▸ Rat.le_refl
    rw [fraction,← Rat.not_lt,Rat.div_lt_iff (Rat.natCast_pos.mpr (by omega)),Rat.one_mul,
      Rat.natCast_lt_natCast] at le
    omega
  · rintro ⟨pos,le⟩
    exact fraction_of_le pos le

/-- Integer samples of a rational ramp use the same clamped tick fraction. -/
theorem sample_ticks (r : Ramp) {duration : Nat} (h : r.duration = duration) (elapsed : Nat) :
    r.sample elapsed = r.start + (r.finish - r.start) * fraction duration elapsed := by
  have pos := r.positive
  rw [h] at pos
  by_cases zero : elapsed = 0
  · simp [zero,sample,Rat.add_zero]
  by_cases full : duration ≤ elapsed
  · rw [r.after _ (by rw [h]; exact Rat.natCast_le_natCast.mpr full),
      fraction_of_le (Rat.natCast_pos.mp pos) full,Rat.mul_one]
    grind
  rw [sample,h,ite_eq_right (Rat.not_le.mpr (Rat.natCast_pos.mpr (by omega))),
    ite_eq_right (by rw [Rat.natCast_le_natCast]; exact full),
    fraction_of_pos (Rat.natCast_pos.mp pos),Nat.min_eq_left (by omega)]

end Ramp
end Gamelib
