import Gamelib.Core.Foundation

namespace Gamelib

/-- A scalar coordinate in which adding one period preserves the position. -/
structure Circular where
  period : Rat
  positive : 0 < period := by decide +kernel
  deriving Repr, DecidableEq

namespace Circular
variable (c : Circular)

/-- The representative in [0, period). -/
def wrap (x : Rat) := x - ((x / c.period).floor : Rat) * c.period

theorem wrap_bounds (x : Rat) : 0 ≤ c.wrap x ∧ c.wrap x < c.period := by
  have lo := Rat.mul_le_mul_of_nonneg_right (Rat.floor_le (x / c.period))
    (Rat.le_of_lt c.positive)
  have hi := Rat.mul_lt_mul_of_pos_right (Rat.lt_floor_add_one (x / c.period)) c.positive
  rw [Rat.div_mul_cancel (Rat.ne_of_gt c.positive)] at lo hi
  rw [Rat.intCast_add,Rat.intCast_one,Rat.add_mul,Rat.one_mul] at hi
  unfold wrap
  grind

theorem wrap_shift (x : Rat) (n : Int) :
    c.wrap (x + (n : Rat) * c.period) = c.wrap x := by
  have eq : (x + (n : Rat) * c.period) / c.period = x / c.period + n := by
    rw [Rat.div_def,Rat.add_mul,← Rat.div_def,← Rat.div_def,
      Rat.mul_div_cancel (Rat.ne_of_gt c.positive)]
  unfold wrap
  rw [eq,Rat.floor_add_intCast,Rat.intCast_add,Rat.add_mul]
  grind

/-- Signed shortest displacement. Exact half turns use the negative direction. -/
def delta (a b : Rat) :=
  let d := c.wrap (b-a)
  if d + d < c.period then d else d - c.period

/-- Either endpoint may be written with any number of whole turns. -/
theorem delta_shift (a b : Rat) (m n : Int) :
    c.delta (a + (m : Rat) * c.period) (b + (n : Rat) * c.period) = c.delta a b := by
  have eq : b + (n : Rat) * c.period - (a + (m : Rat) * c.period) =
      b - a + ((n-m : Int) : Rat) * c.period := by
    rw [Rat.intCast_sub]
    grind
  unfold delta
  rw [eq,wrap_shift]

theorem delta_bounds (a b : Rat) :
    -c.period ≤ c.delta a b + c.delta a b ∧ c.delta a b + c.delta a b < c.period := by
  have := c.wrap_bounds (b-a)
  have := c.positive
  unfold delta
  dsimp only
  split <;> grind

private theorem turns (a b : Rat) :
    ∃ n : Int, b - a = c.delta a b + (n : Rat) * c.period := by
  let k := ((b-a)/c.period).floor
  unfold delta
  dsimp only
  split
  · exact ⟨k,by unfold wrap k; grind⟩
  · refine ⟨k+1,?_⟩
    rw [Rat.intCast_add,Rat.intCast_one,Rat.add_mul,Rat.one_mul]
    unfold wrap k
    grind

theorem arrival (a b : Rat) : c.wrap (a + c.delta a b) = c.wrap b := by
  obtain ⟨n,h⟩ := c.turns a b
  have eq : b = a + c.delta a b + (n : Rat) * c.period := by grind
  exact (c.wrap_shift _ n).symm.trans (congrArg c.wrap eq.symm)

theorem shortest (a b : Rat) (n : Int) :
    (c.delta a b).abs ≤ (b - a + (n : Rat) * c.period).abs := by
  obtain ⟨k,h⟩ := c.turns a b
  rw [h,Rat.add_assoc,← Rat.add_mul,← Rat.intCast_add]
  have bounds := c.delta_bounds a b
  have pos := Rat.le_of_lt c.positive
  by_cases zero : k+n = 0
  · simp [zero,Rat.zero_mul,Rat.add_zero]
  unfold Rat.abs
  by_cases lt : k+n < 0
  · have le := Rat.intCast_le_intCast.mpr (show k+n+1 ≤ 0 by omega)
    have := Rat.mul_le_mul_of_nonneg_right le pos
    rw [Rat.intCast_add,Rat.intCast_one,Rat.add_mul,Rat.one_mul] at this
    simp only [Rat.intCast_zero,Rat.zero_mul] at this
    grind
  · have le := Rat.intCast_le_intCast.mpr (show 1 ≤ k+n by omega)
    have := Rat.mul_le_mul_of_nonneg_right le pos
    rw [Rat.intCast_one,Rat.one_mul] at this
    grind

end Circular
end Gamelib
