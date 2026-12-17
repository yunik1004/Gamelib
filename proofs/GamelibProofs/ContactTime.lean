import GamelibProofs.RealGeometry
import Gamelib.Physics.ContactTime

/-! Transfer the computed quadratic contact window to real time. -/

namespace Gamelib.Quadratic

variable (q : Quadratic)

/-- Evaluate the same rational coefficients at a real time. -/
noncomputable def valueReal (t : ℝ) : ℝ := q.a * t * t + q.b * t + q.c

private theorem continuousValue : Continuous q.valueReal := by
  unfold valueReal
  fun_prop

private theorem castValue (r : ℚ) : q.valueReal r = (q.value r : ℝ) := by
  simp [valueReal,value]

-- Approximate a positive real time from below. This also works at a closed
-- right endpoint without requiring any claim beyond it.
private theorem lowerAt {t bound : ℝ} (positive : 0 < t)
    (h : ∀ r : ℚ, 0 ≤ r → (r : ℝ) < t → bound ≤ q.valueReal r) :
    bound ≤ q.valueReal t := by
  by_contra! lt
  have near := (isOpen_lt q.continuousValue (continuous_const (y := bound))).mem_nhds lt
  obtain ⟨l,u,⟨hl,hu⟩,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨r,above,below⟩ := exists_rat_btwn (max_lt hl positive)
  obtain ⟨left,pos⟩ := max_lt_iff.mp above
  exact (not_lt.mpr (h r (Rat.cast_nonneg.mp pos.le) below))
    (inside ⟨left,below.trans hu⟩)

-- Strict positivity needs a positive minimum. Density alone can miss tangency.
private theorem positiveThrough {stop : ℚ} (clear : ∀ r : ℚ, 0 ≤ r → r ≤ stop → 0 < q.value r)
    (t : ℝ) (start : 0 ≤ t) (finish : t ≤ stop) : 0 < q.valueReal t := by
  have valid := Rat.cast_nonneg.mp (start.trans finish)
  obtain ⟨lo,hi,best⟩ := q.minimumTime_spec stop valid
  rcases start.eq_or_lt with eq | pos
  · rw [← eq, ← Rat.cast_zero, castValue]
    exact Rat.cast_pos.mpr (clear 0 (le_refl _) valid)
  refine lt_of_lt_of_le (Rat.cast_pos.mpr (clear _ lo hi)) (q.lowerAt pos ?_)
  intro r hr lt
  rw [castValue]
  exact Rat.cast_le.mpr (best r hr (Rat.cast_le.mp (lt.le.trans finish)))

variable {deadline lo hi : ℚ} {bits : ℕ}

/-- No real time before the returned window can have contact. -/
theorem contactWindow_clear_real (found : q.contactWindow deadline bits = some (lo,hi))
    (t : ℝ) (start : 0 ≤ t) (before : t < lo) : 0 < q.valueReal t := by
  obtain ⟨r,after,lt⟩ := exists_rat_btwn before
  have clear := (q.contactWindow_spec found).2.2.2.2.1
  exact q.positiveThrough (fun s hs le => clear s hs (le.trans_lt (Rat.cast_lt.mp lt)))
    t start after.le

/-- Starting above the surface ensures an actual real zero in the window. -/
theorem contactWindow_real (initial : 0 < q.value 0)
    (found : q.contactWindow deadline bits = some (lo,hi)) :
    ∃ t ∈ Set.Icc (lo : ℝ) (hi : ℝ), q.valueReal t = 0 := by
  obtain ⟨start,ordered,_,hit,clear,_⟩ := q.contactWindow_spec found
  have lower : 0 ≤ q.valueReal lo := by
    rcases start.eq_or_lt with eq | pos
    · rw [castValue,← eq]
      exact Rat.cast_nonneg.mpr initial.le
    apply q.lowerAt (Rat.cast_pos.mpr pos)
    intro r hr lt
    rw [castValue]
    exact Rat.cast_nonneg.mpr (clear r hr (Rat.cast_lt.mp lt)).le
  have upper : q.valueReal hi ≤ 0 := by rw [castValue]; exact Rat.cast_nonpos.mpr hit
  exact intermediate_value_Icc' (Rat.cast_le.mpr ordered) q.continuousValue.continuousOn
    ⟨upper,lower⟩

/-- A negative deadline gives an empty interval. For all other deadlines
failure means that the gap stays strictly positive over the real interval. -/
theorem contactWindow_none_real (deadline : ℚ) (bits : ℕ) :
    q.contactWindow deadline bits = none ↔
      ∀ t : ℝ, 0 ≤ t → t ≤ deadline → 0 < q.valueReal t := by
  rw [contactWindow_none_iff]
  refine ⟨fun clear => q.positiveThrough clear,?_⟩
  intro clear r hr le
  have pos := clear r (Rat.cast_nonneg.mpr hr) (Rat.cast_le.mpr le)
  rw [castValue] at pos
  exact Rat.cast_pos.mp pos

end Gamelib.Quadratic
