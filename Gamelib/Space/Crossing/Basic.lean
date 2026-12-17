import Gamelib.Core.History

/-! Locate forward threshold crossings between two signed distance samples. -/

namespace Gamelib.Crossing

/-- Fraction of a linear step at which the signed distance is zero.
`reach` includes the end of the step and `exceed` includes the start.
Stationary and backward steps return `none`. -/
def fraction? (mode : Crossing) (before after : Rat) : Option Rat :=
  let crosses := match mode with
    | .reach => before < 0 && 0 ≤ after
    | .exceed => before ≤ 0 && 0 < after
  if crosses then some (-before / (after - before)) else none

variable (mode : Crossing) {before after t : Rat}

theorem fraction?_eq_some_iff :
    mode.fraction? before after = some t ↔
      (match mode with
       | .reach => before < 0 ∧ 0 ≤ after
       | .exceed => before ≤ 0 ∧ 0 < after) ∧ t = -before / (after - before) := by
  cases mode <;> simp [fraction?] <;> grind

theorem fraction_bounds (ok : mode.fraction? before after = some t) :
    match mode with
    | .reach => 0 < t ∧ t ≤ 1
    | .exceed => 0 ≤ t ∧ t < 1 := by
  obtain ⟨crosses,rfl⟩ := (mode.fraction?_eq_some_iff).mp ok
  have pos : 0 < after - before := by cases mode <;> grind
  cases mode
  · change 0 < _ ∧ _ ≤ 1
    rw [Rat.lt_div_iff pos,← Rat.not_lt,Rat.lt_div_iff pos]
    grind
  · change 0 ≤ _ ∧ _ < 1
    rw [← Rat.not_lt,Rat.div_lt_iff pos,Rat.div_lt_iff pos]
    grind

theorem fraction_zero (ok : mode.fraction? before after = some t) :
    before + t * (after - before) = 0 := by
  obtain ⟨crosses,rfl⟩ := (mode.fraction?_eq_some_iff).mp ok
  have pos : 0 < after - before := by cases mode <;> grind
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  grind

theorem fraction?_unique {u : Rat} (ok : mode.fraction? before after = some t)
    (zero : before + u * (after - before) = 0) : t = u := by
  obtain ⟨crosses,rfl⟩ := (mode.fraction?_eq_some_iff).mp ok
  have pos : 0 < after - before := by cases mode <;> grind
  rw [show -before = u * (after - before) by grind,Rat.mul_div_cancel (Rat.ne_of_gt pos)]

/-- A nondecreasing step crosses exactly when one of its pieces crosses.
At a zero split point, `reach` counts the first piece and `exceed` the second. -/
theorem fraction?_split {a b c : Rat} (ab : a ≤ b) (bc : b ≤ c) :
    ((mode.fraction? a c).isSome ↔ (mode.fraction? a b).isSome ∨ (mode.fraction? b c).isSome) ∧
    ¬ ((mode.fraction? a b).isSome ∧ (mode.fraction? b c).isSome) := by
  cases mode <;> simp [fraction?] <;> grind

theorem fraction?_isSome_iff_fires (threshold before after : Nat) :
    (mode.fraction? (before - (threshold : Rat)) (after - (threshold : Rat))).isSome ↔
      mode.fires threshold before after := by
  cases mode <;> simp [fraction?,fires] <;>
    rw [← Rat.natCast_lt_natCast,← Rat.natCast_le_natCast] <;> grind

end Gamelib.Crossing
