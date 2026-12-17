import Gamelib.Core.Distribution

/-! Compute exact means, variance and weighted scores. -/

namespace Gamelib.Distribution

variable {A : Type}

def certain (x : A) : Distribution A := ⟨[(x,1)],by simp⟩

/-- Percent tables require an exact total. Ordinary distributions accept relative weights. -/
def percent (xs : List (A × Nat)) (total : (xs.map Prod.snd).sum = 100 := by decide) :
    Distribution A := ⟨xs,by omega⟩

def variance (d : Distribution A) (value : A → Rat) :=
  let mean := d.expectation value
  d.expectation fun a => (value a - mean) ^ 2

theorem weightedSum_cons (score : A → Rat) (a : A) (n : Nat) (xs : List (A × Nat)) :
    weightedSum ((a,n)::xs) score = score a * n + weightedSum xs score := by
  simp [weightedSum]

theorem expectation_total (d : Distribution A) (score : A → Rat) :
    d.expectation score * ((d.entries.map Prod.snd).sum : Rat) = weightedSum d.entries score :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive))

/-- Multiplying an exact mean by the original weight total recovers the
whole-unit sum, including repeated keys. -/
theorem expectation_nat_total (d : Distribution A) (score : A → Nat) :
    d.expectation (fun a => (score a : Rat)) * ((d.entries.map Prod.snd).sum : Rat) =
      (((d.entries.map fun p => score p.1 * p.2).sum : Nat) : Rat) := by
  rw [expectation_total]
  generalize d.entries = xs
  induction xs with
  | nil => simp [weightedSum]
  | cons p xs ih =>
    simp only [weightedSum,List.map_cons,List.sum_cons,Rat.natCast_add,Rat.natCast_mul] at ih ⊢
    rw [ih]

/-- Only positive-weight entries can affect an expectation. -/
theorem expectation_congr (d : Distribution A) {f g : A → Rat}
    (agree : ∀ a w, (a,w) ∈ d.entries → 0 < w → f a = g a) :
    d.expectation f = d.expectation g := by
  dsimp only [expectation]
  congr 2
  apply List.map_congr_left
  rintro ⟨a,w⟩ entry
  by_cases h : w = 0
  · simp [h]
  · rw [agree a w entry (Nat.pos_of_ne_zero h)]

/-- The mean of a sum equals the sum of the means. -/
theorem expectation_add (d : Distribution A) (f g : A → Rat) :
    d.expectation (fun a => f a + g a) = d.expectation f + d.expectation g := by
  unfold expectation
  dsimp only
  rw [Rat.div_def,Rat.div_def,Rat.div_def,← Rat.add_mul]
  congr 1
  generalize d.entries = xs
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [Rat.add_mul]
    grind

/-- Raising the score of every listed outcome cannot lower the mean. -/
theorem expectation_mono (d : Distribution A) {f g : A → Rat}
    (le : ∀ x ∈ d.entries.map Prod.fst, f x ≤ g x) : d.expectation f ≤ d.expectation g := by
  have pos := Rat.natCast_pos.mpr d.positive
  apply Rat.not_lt.mp
  unfold expectation
  rw [Rat.div_lt_iff pos,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  apply Rat.not_lt.mpr
  generalize d.entries = xs at le ⊢
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Rat.le_trans (Rat.add_le_add_right.mpr
      (Rat.mul_le_mul_of_nonneg_right (le x.1 (by simp)) Rat.natCast_nonneg))
      (Rat.add_le_add_left.mpr (ih fun y mem => le y (List.mem_cons_of_mem _ mem)))

theorem expectation_mul_const (d : Distribution A) (c : Rat) (f : A → Rat) :
    d.expectation (fun a => c * f a) = c * d.expectation f := by
  unfold expectation
  dsimp only
  rw [Rat.div_def,Rat.div_def,← Rat.mul_assoc]
  congr 1
  generalize d.entries = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [Rat.mul_add,Rat.mul_assoc]

theorem expectation_add_const (d : Distribution A) (c : Rat) (f : A → Rat) :
    d.expectation (fun x => c + f x) = c + d.expectation f := by
  have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive)
  rw [← Rat.mul_div_cancel (a := c + d.expectation f) nz]
  change weightedSum d.entries (fun x => c + f x) / ((d.entries.map Prod.snd).sum : Rat) = _
  congr 1
  rw [Rat.add_mul,expectation_total]
  generalize d.entries = xs
  induction xs with
  | nil => simp [weightedSum,Rat.add_zero]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    rw [weightedSum_cons,weightedSum_cons,ih,List.map_cons,List.sum_cons,Rat.natCast_add,
      Rat.mul_add,Rat.add_mul,Rat.add_assoc,Rat.add_assoc,← Rat.add_assoc (f a * n),
      Rat.add_comm (f a * n),Rat.add_assoc]

/-- When pointwise improvements leave the mean unchanged, a secondary comparison
on tied outcomes holds in expectation. Zero-weight entries need no special premise. -/
theorem expectation_mono_on_ties (d : Distribution A) {f g u v : A → Rat}
    (le : ∀ x, f x ≤ g x) (tie : ∀ x, f x = g x → u x ≤ v x)
    (eq : d.expectation f = d.expectation g) : d.expectation u ≤ d.expectation v := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr d.positive)
  have same := congrArg (fun x : Rat => x * ((d.entries.map Prod.snd).sum : Rat)) eq
  simp only [expectation_total] at same ⊢
  suffices ∀ xs, weightedSum xs f ≤ weightedSum xs g ∧
      (weightedSum xs f = weightedSum xs g → weightedSum xs u ≤ weightedSum xs v) from
    (this _).2 same
  intro xs
  induction xs with
  | nil => exact ⟨Rat.le_refl,fun _ => Rat.le_refl⟩
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    simp only [weightedSum_cons]
    have head := Rat.mul_le_mul_of_nonneg_right (le a) (Rat.natCast_nonneg (a := n))
    refine ⟨Rat.le_trans (Rat.add_le_add_right.mpr head) (Rat.add_le_add_left.mpr ih.1),?_⟩
    intro h
    have tail := Rat.le_antisymm ih.1 (Rat.add_le_add_left.mp
      (Rat.le_trans (Rat.add_le_add_right.mpr head) (by rw [h]; exact Rat.le_refl)))
    rw [tail] at h
    refine Rat.le_trans (Rat.add_le_add_right.mpr ?_) (Rat.add_le_add_left.mpr (ih.2 tail))
    by_cases z : n = 0
    · simp [z]
    have rev : g a * n ≤ f a * n := (Rat.add_le_add_right (c := weightedSum xs g)).mp (by rw [h]; exact Rat.le_refl)
    exact Rat.mul_le_mul_of_nonneg_right (tie a (Rat.le_antisymm (le a)
      (Rat.le_of_mul_le_mul_right rev (Rat.natCast_pos.mpr (by omega))))) Rat.natCast_nonneg

theorem expectation_certain (x : A) (score : A → Rat) :
    (certain x).expectation score = score x := by
  have nz : (1 : Rat) ≠ 0 := by decide
  simpa [certain,expectation,Rat.add_zero] using (Rat.mul_div_cancel (a := score x) nz)

theorem expectation_zero (d : Distribution A) : d.expectation (fun _ => 0) = 0 := by
  have h : (d.entries.map fun _ => (0 : Rat)).sum = 0 := by
    induction d.entries with
    | nil => rfl
    | cons x xs ih => simp [ih,Rat.add_zero]
  simp [expectation,h,Rat.div_def,Rat.zero_mul]

/-- A constant score has the same mean under every distribution. -/
theorem expectation_const (d : Distribution A) (c : Rat) :
    d.expectation (fun _ => c) = c := by
  simpa [expectation_zero,Rat.add_zero] using d.expectation_add_const c (fun _ => 0)

end Gamelib.Distribution
