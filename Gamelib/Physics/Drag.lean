namespace Gamelib.Motion

private def tailBound (y term : Rat) (n : Nat) : Rat :=
  (term * y / (n+1 : Nat)) / (1 - y / (n+2 : Nat))

private def dragSeries (y : Rat) (order : Nat) : Rat × Rat :=
  order.fold (fun i _ state =>
    let term := state.1 * y / (i+1 : Nat)
    (term, state.2 + term)) (1, 1)

/-- Enclose exp(-x) by reciprocating a positive Taylor sum and a geometric tail bound.
Split x into equal pieces of size at most one before raising the bounds to a power. -/
def dragBounds (x : Rat) (order : Nat) : Option (Rat × Rat) := do
  guard (0 ≤ x)
  let pieces := max 1 x.ceil.toNat
  let y := x / pieces
  let (term, total) := dragSeries y order
  let tail := tailBound y term order
  return ((1/(total+tail))^pieces,(1/total)^pieces)

private theorem quotient_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a/b := by
  rw [← Rat.not_lt, Rat.div_lt_iff hb, Rat.zero_mul, Rat.not_lt]
  exact ha

private theorem quotient_le {a b c : Rat} (hb : 0 < b) (h : a ≤ c*b) : a/b ≤ c := by
  rw [← Rat.not_lt, Rat.lt_div_iff hb, Rat.not_lt]
  exact h

private theorem series_bounds {y : Rat} (hy : 0 ≤ y) (n : Nat) :
    0 ≤ (dragSeries y n).1 ∧ 1 ≤ (dragSeries y n).2 := by
  induction n with
  | zero => exact ⟨show (0 : Rat) ≤ 1 by decide, Rat.le_refl⟩
  | succ n ih =>
    have step := quotient_nonneg (Rat.mul_nonneg ih.1 hy)
      (Rat.natCast_pos.mpr (Nat.succ_pos n))
    simp only [dragSeries, Nat.fold_succ] at *
    exact ⟨step, by grind⟩

private theorem power_bounds {a b : Rat} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (n : Nat) :
    0 < a^n ∧ a^n ≤ b^n ∧ b^n ≤ 1 := by
  refine ⟨Rat.pow_pos ha, ?_⟩
  have h : 0 ≤ b := by grind
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have aa : 0 ≤ a := by grind
    have left := Rat.mul_le_mul_of_nonneg_right ih.1 aa
    have mid := Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (n := n) h)
    have right := Rat.mul_le_mul_of_nonneg_right ih.2 h
    rw [Rat.one_mul] at right
    exact ⟨Rat.le_trans left mid, Rat.le_trans right hb⟩

private theorem reciprocal_bounds {s t : Rat} (hs : 1 ≤ s) (ht : 0 ≤ t) (n : Nat) :
    0 < (1/(s+t))^n ∧ (1/(s+t))^n ≤ (1/s)^n ∧ (1/s)^n ≤ 1 := by
  have pos : 0 < s := by grind
  have sum : 0 < s+t := by grind
  have lo : 0 < 1/(s+t) := (Rat.lt_div_iff sum).mpr (by grind)
  have hi : 0 < 1/s := (Rat.lt_div_iff pos).mpr (by grind)
  apply power_bounds lo
  · apply quotient_le sum
    have le := Rat.mul_le_mul_of_nonneg_left (show s ≤ s+t by grind) (show 0 ≤ 1/s by grind)
    rwa [Rat.div_mul_cancel (show s ≠ 0 by grind)] at le
  · exact quotient_le pos (by simpa using hs)

private def dragTail (y : Rat) (n : Nat) : Rat :=
  tailBound y (dragSeries y n).1 n

private theorem tail_step {y : Rat} (hy : 0 ≤ y) (top : y ≤ 1) (n : Nat) :
    dragTail y (n+1) + (dragSeries y (n+1)).1 ≤ dragTail y n := by
  let p := y / (n+2 : Nat)
  let q := y / (n+3 : Nat)
  let a := (dragSeries y (n+1)).1
  have pos : 0 < ((n+2 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have small : p < 1 := by
    apply (Rat.div_lt_iff pos).mpr
    have hn : (2 : Rat) ≤ ↑(n+2 : Nat) := Rat.natCast_le_natCast.mpr (by omega : 2 ≤ n+2)
    grind
  have nn : 0 ≤ p := quotient_nonneg hy pos
  have le : q ≤ p := by
    apply quotient_le (Rat.natCast_pos.mpr (by omega))
    have h := Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (by omega : n+2 ≤ n+3)) nn
    rwa [show p * ↑(n+2 : Nat) = y from Rat.div_mul_cancel (Rat.ne_of_gt pos)] at h
  have prev : dragTail y n = a / (1-p) := by
    simp only [dragTail, tailBound, a, p, dragSeries, Nat.fold_succ]
  have next : dragTail y (n+1) = a*p / (1-q) := by
    simp only [dragTail, tailBound, a, p, q, Rat.div_def, Rat.mul_assoc]
  have den : 0 < 1-q := by grind
  have num := Rat.mul_nonneg (show 0 ≤ a from (series_bounds hy (n+1)).1) nn
  have step := Rat.mul_le_mul_of_nonneg_left (show 1-p ≤ 1-q by grind)
    (quotient_nonneg num den)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt den)] at step
  rw [prev, next, ← Rat.not_lt, Rat.div_lt_iff (show 0 < 1-p by grind), Rat.not_lt]
  change (a*p / (1-q) + a) * (1-p) ≤ a
  grind

private theorem term_le_one {y : Rat} (hy : 0 ≤ y) (top : y ≤ 1) (n : Nat) :
    (dragSeries y n).1 ≤ 1 := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have term := Rat.mul_le_mul_of_nonneg_right ih hy
    have hn : (1 : Rat) ≤ ↑(n+1 : Nat) := Rat.natCast_le_natCast.mpr (by omega : 1 ≤ n+1)
    simp only [dragSeries,Nat.fold_succ] at term ⊢
    apply quotient_le (Rat.natCast_pos.mpr (Nat.succ_pos n))
    grind

private theorem tail_width {y : Rat} (hy : 0 ≤ y) (top : y ≤ 1) (n : Nat) :
    dragTail y n ≤ 2 / (n+1 : Nat) := by
  have half : y / (n+2 : Nat) ≤ 1/2 := by
    apply quotient_le (Rat.natCast_pos.mpr (by omega))
    have hn : (2 : Rat) ≤ ↑(n+2 : Nat) := Rat.natCast_le_natCast.mpr (by omega : 2 ≤ n+2)
    grind
  have pos := Rat.natCast_pos.mpr (Nat.succ_pos n)
  apply quotient_le (show 0 < 1 - y / (n+2 : Nat) by grind)
  apply quotient_le pos
  rw [Rat.mul_assoc, Rat.mul_comm (1 - _), ← Rat.mul_assoc,
    Rat.div_mul_cancel (show (↑(n+1 : Nat) : Rat) ≠ 0 by grind)]
  have term := Rat.mul_le_mul_of_nonneg_right (term_le_one hy top n) hy
  grind

private theorem reciprocal_width {s t : Rat} (hs : 1 ≤ s) (ht : 0 ≤ t) (n : Nat) :
    (1/s)^n - (1/(s+t))^n ≤ (n : Rat) * t := by
  have ⟨lo,ord,hi⟩ := reciprocal_bounds hs ht 1
  simp only [Rat.pow_one] at lo ord hi
  have gap : 1/s - 1/(s+t) ≤ t := by
    have le := Rat.mul_le_mul_of_nonneg_right (show 1/s ≤ s+t by grind) ht
    have cancel₁ : 1/s*s = 1 := Rat.div_mul_cancel (by grind)
    have cancel₂ : 1/(s+t)*(s+t) = 1 := Rat.div_mul_cancel (by grind)
    rw [← Rat.not_lt, ← Rat.mul_lt_mul_right (show 0 < s+t by grind)]
    grind
  induction n with
  | zero => simp <;> grind
  | succ n ih =>
    have ⟨pos,ordered,upper⟩ := reciprocal_bounds hs ht n
    have diff := Rat.mul_le_mul_of_nonneg_left hi
      (show 0 ≤ (1/s)^n - (1/(s+t))^n by grind)
    have term := Rat.mul_le_mul_of_nonneg_right
      (Rat.le_trans ordered upper) (show 0 ≤ 1/s - 1/(s+t) by grind)
    rw [Rat.pow_succ,Rat.pow_succ,Rat.natCast_add]
    grind

private theorem piece_bounds {x : Rat} (hx : 0 ≤ x) :
    0 ≤ x / (max 1 x.ceil.toNat : Nat) ∧ x / (max 1 x.ceil.toNat : Nat) ≤ 1 := by
  let pieces := max 1 x.ceil.toNat
  have hp : 0 < (pieces : Rat) := Rat.natCast_pos.mpr (by unfold pieces; omega)
  have bound : x.ceil ≤ (pieces : Int) := by unfold pieces; omega
  refine ⟨quotient_nonneg hx hp, quotient_le hp ?_⟩
  simpa only [Rat.intCast_natCast, Rat.one_mul] using
    Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr bound)

private theorem tail_nonneg {y : Rat} (hy : 0 ≤ y) (top : y ≤ 1) (n : Nat) :
    0 ≤ dragTail y n := by
  have div : y / (n+2 : Nat) < 1 := by
    apply (Rat.div_lt_iff (Rat.natCast_pos.mpr (by omega))).mpr
    have hn : (2 : Rat) ≤ ↑(n+2 : Nat) := Rat.natCast_le_natCast.mpr (by omega : 2 ≤ n+2)
    grind
  exact quotient_nonneg
    (quotient_nonneg (Rat.mul_nonneg (series_bounds hy n).1 hy) (Rat.natCast_pos.mpr (Nat.succ_pos n)))
    (show 0 < 1 - y / (n+2 : Nat) by grind)

private theorem bounds_eq {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    let k := max 1 x.ceil.toNat
    let y := x / k
    let s := (dragSeries y n).2
    dragBounds x n = some ((1/(s + dragTail y n))^k, (1/s)^k) := by
  simp [dragBounds, guard, hx, dragTail]

/-- Every nonnegative exposure admits a bracket at every order. -/
theorem dragBounds_exists {x : Rat} (n : Nat) (hx : 0 ≤ x) :
    ∃ lo hi, dragBounds x n = some (lo,hi) := ⟨_, _, bounds_eq hx n⟩

private theorem exposure_nonneg {x lo hi : Rat} {n : Nat}
    (h : dragBounds x n = some (lo, hi)) : 0 ≤ x := by
  by_cases ok : 0 ≤ x
  · exact ok
  simp [dragBounds, guard, ok, failure] at h

/-- Every returned interval is ordered and contains only positive multipliers at most one. -/
theorem dragBounds_spec {x : Rat} {n : Nat} {lo hi : Rat}
    (h : dragBounds x n = some (lo, hi)) : 0 < lo ∧ lo ≤ hi ∧ hi ≤ 1 := by
  have hx := exposure_nonneg h
  obtain ⟨hy,top⟩ := piece_bounds hx
  rw [bounds_eq hx] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact reciprocal_bounds (series_bounds hy n).2 (tail_nonneg hy top n) _

/-- A conservative width bound that tends to zero as the order increases. -/
theorem dragBounds_width {x lo hi : Rat} {n : Nat}
    (h : dragBounds x n = some (lo,hi)) :
    hi - lo ≤ (max 1 x.ceil.toNat : Nat) * (2 / (n+1 : Nat) : Rat) := by
  have hx := exposure_nonneg h
  obtain ⟨hy,top⟩ := piece_bounds hx
  rw [bounds_eq hx] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact Rat.le_trans (reciprocal_width (series_bounds hy n).2 (tail_nonneg hy top n) _)
    (Rat.mul_le_mul_of_nonneg_left (tail_width hy top n) Rat.natCast_nonneg)

private theorem sums_nested {y : Rat} (hy : 0 ≤ y) (top : y ≤ 1) {m n : Nat} (le : m ≤ n) :
    (dragSeries y m).2 ≤ (dragSeries y n).2 ∧
    (dragSeries y n).2 + dragTail y n ≤ (dragSeries y m).2 + dragTail y m := by
  induction le with
  | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | @step n _ ih =>
    have add : (dragSeries y (n+1)).2 =
        (dragSeries y n).2 + (dragSeries y (n+1)).1 := by
      simp only [dragSeries, Nat.fold_succ]
    have pos := (series_bounds hy (n+1)).1
    have small := tail_step hy top n
    grind

private theorem reciprocal_mono {a b : Rat} (ha : 1 ≤ a) (le : a ≤ b) (k : Nat) :
    (1/b)^k ≤ (1/a)^k := by
  have h := (reciprocal_bounds ha (show 0 ≤ b-a by grind) k).2.1
  rwa [show a + (b-a) = b by grind] at h

/-- Increasing the order can only shrink the interval. -/
theorem dragBounds_refines {x lo hi lo' hi' : Rat} {m n : Nat} (le : m ≤ n)
    (a : dragBounds x m = some (lo,hi)) (b : dragBounds x n = some (lo',hi')) :
    lo ≤ lo' ∧ hi' ≤ hi := by
  have hx := exposure_nonneg a
  obtain ⟨hy,top⟩ := piece_bounds hx
  rw [bounds_eq hx] at a b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj a)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj b)
  have sums := sums_nested hy top le
  have base := (series_bounds hy m).2
  have tail := tail_nonneg hy top n
  exact ⟨reciprocal_mono (by grind) sums.2 _, reciprocal_mono base sums.1 _⟩

/-- The tolerance applies to the multiplier. Reject an insufficient series order. -/
def damp (velocity rate elapsed tolerance : Rat) (order : Nat := 8) : Option Rat := do
  guard (rate ≥ 0 && elapsed ≥ 0 && tolerance ≥ 0)
  if rate == 0 || elapsed == 0 then return velocity
  let (lo,hi) ← dragBounds (rate * elapsed) order
  guard (hi - lo ≤ 2 * tolerance)
  return velocity * ((lo+hi)/2)

theorem damp_zero (v r tol : Rat) (n : Nat) (hr : r ≥ 0) (ht : tol ≥ 0) :
    damp v r 0 tol n = some v := by
  simp [damp,hr,ht,guard]

/-- A zero rate preserves velocity at every nonnegative elapsed time. -/
theorem damp_zero_rate (v t tol : Rat) (n : Nat) (ht : 0 ≤ t) (htol : 0 ≤ tol) :
    damp v 0 t tol n = some v := by
  simp [damp, ht, htol, guard]

/-- For nonzero rate and duration, characterize acceptance and the exact returned velocity. -/
theorem damp_iff (v r t tol out lo hi : Rat) (n : Nat) (hr : r ≠ 0) (ht : t ≠ 0)
    (h : dragBounds (r * t) n = some (lo,hi)) :
    damp v r t tol n = some out ↔
      0 ≤ r ∧ 0 ≤ t ∧ 0 ≤ tol ∧ hi - lo ≤ 2 * tol ∧ v * ((lo+hi)/2) = out := by
  simp [damp, guard, hr, ht, h]
  split <;> split <;> simp [failure] <;> grind

/-- Compare the returned velocity with any multiplier in the computed interval.
The multiplier tolerance scales by the magnitude of the input velocity. -/
theorem damp_error_bound {v r t tol out lo hi : Rat} {n : Nat} (hr : r ≠ 0) (ht : t ≠ 0)
    (bounds : dragBounds (r * t) n = some (lo, hi)) (accepted : damp v r t tol n = some out)
    (f : Rat) (a : lo ≤ f) (b : f ≤ hi) :
    let limit := max v (-v) * tol
    (-limit) ≤ out - v*f ∧ out - v*f ≤ limit := by
  obtain ⟨_, _, _, w, rfl⟩ := (damp_iff v r t tol out lo hi n hr ht bounds).mp accepted
  have hl : -tol ≤ (lo+hi)/2-f := by grind
  have hu : (lo+hi)/2-f ≤ tol := by grind
  have dist (x y z : Rat) : x * (y - z) = x*y - x*z := by grind
  by_cases h : 0 ≤ v
  · have low := Rat.mul_le_mul_of_nonneg_left hl h
    have high := Rat.mul_le_mul_of_nonneg_left hu h
    simp only [dist, Rat.mul_neg] at low high
    rw [show max v (-v) = v by grind]
    grind
  · have hn : 0 ≤ -v := by grind
    have low := Rat.mul_le_mul_of_nonneg_left hl hn
    have high := Rat.mul_le_mul_of_nonneg_left hu hn
    simp only [dist, Rat.neg_mul, Rat.mul_neg] at low high
    rw [show max v (-v) = -v by grind, Rat.neg_mul]
    grind

/-- An accepted drag step preserves the direction and cannot increase the speed. -/
theorem damp_contraction {v r t tol out : Rat} {n : Nat}
    (accepted : damp v r t tol n = some out) :
    ∃ f : Rat, 0 < f ∧ f ≤ 1 ∧ out = v*f := by
  by_cases zero : r = 0 ∨ t = 0
  · refine ⟨1, by decide, Rat.le_refl, ?_⟩
    simp [damp, guard, zero] at accepted
    split at accepted <;> simp_all [failure]
  obtain ⟨hr, ht⟩ := not_or.mp zero
  cases h : dragBounds (r * t) n with
  | none =>
    simp [damp, guard, hr, ht, h] at accepted
  | some pair =>
    obtain ⟨lo, hi⟩ := pair
    obtain ⟨_, _, _, _, rfl⟩ := (damp_iff v r t tol out lo hi n hr ht h).mp accepted
    obtain ⟨_, _, _⟩ := dragBounds_spec h
    exact ⟨(lo+hi)/2, by grind, by grind, rfl⟩

/-- A sufficient order for every positive multiplier tolerance. Lower orders can also pass. -/
theorem damp_sufficient {v r t tol : Rat} {n : Nat} (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 < tol)
    (le : (((max 1 (r*t).ceil.toNat : Nat) : Rat) / tol).ceil.toNat ≤ n) :
    (damp v r t tol n).isSome := by
  obtain ⟨lo,hi,bounds⟩ := dragBounds_exists n (Rat.mul_nonneg hr ht)
  have gap : hi - lo ≤ 2 * tol := by
    apply Rat.le_trans (dragBounds_width bounds)
    rw [Int.toNat_le,Rat.ceil_le_iff,Rat.intCast_natCast,← Rat.not_lt,
      Rat.lt_div_iff hp,Rat.not_lt] at le
    have pos : 0 < ((n+1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
    rw [← Rat.not_lt, ← Rat.mul_lt_mul_right pos,Rat.mul_assoc,Rat.mul_assoc,
      Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.natCast_add]
    grind
  have tolpos := Rat.le_of_lt hp
  simp [damp,hr,ht,tolpos,guard,bounds,gap]
  split <;> simp

/-- An accepted order stays acceptable at every higher order. The midpoint can change. -/
theorem damp_refines {v r t tol out : Rat} {m n : Nat} (le : m ≤ n)
    (h : damp v r t tol m = some out) : (damp v r t tol n).isSome := by
  by_cases zero : r = 0 ∨ t = 0
  · simp [damp, guard, zero] at h ⊢
    split at h <;> simp_all [failure]
  obtain ⟨hr,ht⟩ := not_or.mp zero
  cases a : dragBounds (r*t) m with
  | none => simp [damp,guard,hr,ht,a] at h
  | some pair =>
    obtain ⟨lo,hi⟩ := pair
    obtain ⟨pr,pt,pos,gap,_⟩ := (damp_iff _ _ _ _ _ _ _ _ hr ht a).mp h
    obtain ⟨u,w,b⟩ := dragBounds_exists n (Rat.mul_nonneg pr pt)
    have narrower := dragBounds_refines le a b
    have fits : w - u ≤ 2 * tol := by grind
    simp [damp,guard,pr,pt,pos,b,fits,hr,ht]

private theorem positive_gap {x lo hi : Rat} {n : Nat} (hx : 0 < x)
    (h : dragBounds x n = some (lo,hi)) : lo < hi := by
  let k := max 1 x.ceil.toNat
  let y := x / k
  have hk : 0 < k := by unfold k; omega
  have hy : 0 < y := (Rat.lt_div_iff (Rat.natCast_pos.mpr hk)).mpr (by simpa)
  have top : y ≤ 1 := (piece_bounds (Rat.le_of_lt hx)).2
  have term (i : Nat) : 0 < (dragSeries y i).1 := by
    induction i with
    | zero => exact (show (0 : Rat) < 1 by decide)
    | succ i ih =>
      have pos := Rat.mul_pos ih hy
      simp only [dragSeries, Nat.fold_succ]
      exact (Rat.lt_div_iff (Rat.natCast_pos.mpr (Nat.succ_pos i))).mpr (by simpa [dragSeries] using pos)
  have ht : 0 < dragTail y n := by
    have := tail_step (Rat.le_of_lt hy) top n
    have := tail_nonneg (Rat.le_of_lt hy) top (n+1)
    have := term (n+1)
    grind
  rw [bounds_eq (Rat.le_of_lt hx)] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  let s := (dragSeries y n).2
  have hs : 1 ≤ s := (series_bounds (Rat.le_of_lt hy) n).2
  have big : 0 < s + dragTail y n := by grind
  have strict : 1/(s + dragTail y n) < 1/s := by
    rw [Rat.div_lt_iff big]
    have pos : 0 < 1/s := (Rat.lt_div_iff (by grind : 0 < s)).mpr (by grind)
    have step := Rat.mul_lt_mul_of_pos_left (show s < s + dragTail y n by grind) pos
    rwa [Rat.div_mul_cancel (show s ≠ 0 by grind)] at step
  change (1/(s + dragTail y n))^k < (1/s)^k
  obtain ⟨pos,le,_⟩ := reciprocal_bounds hs (Rat.le_of_lt ht) (k-1)
  rw [← Nat.sub_add_cancel hk, Rat.pow_succ, Rat.pow_succ]
  have step := Rat.mul_lt_mul_of_pos_left strict pos
  have step2 := Rat.mul_le_mul_of_nonneg_right le (quotient_nonneg (by decide : (0 : Rat) ≤ 1) (by grind : 0 < s))
  grind

/-- At positive exposure every finite order leaves a nonzero interval width. -/
theorem damp_zero_tolerance {r t : Rat} (v : Rat) (n : Nat) (hr : 0 < r) (ht : 0 < t) :
    damp v r t 0 n = none := by
  have hx := Rat.mul_pos hr ht
  obtain ⟨lo, hi, bounds⟩ := dragBounds_exists n (Rat.le_of_lt hx)
  have gap := positive_gap hx bounds
  have bad : ¬ hi - lo ≤ 0 := by grind
  simp [damp,guard,Rat.ne_of_gt hr,Rat.ne_of_gt ht,bounds,bad,failure]

end Gamelib.Motion
