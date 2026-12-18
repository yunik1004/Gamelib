import Gamelib.Verification.Orbit.Basic

/-! Distinguish convergence, unbounded drift and periodic behavior for a
deterministic market. The state can also carry inventories, debt or a policy. -/

namespace Gamelib.MarketDynamics

variable {S : Type} (step : S → S) (start : S)

/-- State after a whole number of updates. -/
def after (n : Nat) : S := Nat.repeat step n start

@[simp] theorem after_zero : after step start 0 = start := rfl
@[simp] theorem after_succ (n : Nat) :
    after step start (n+1) = step (after step start n) := rfl

/-- Number of steps sufficient to cover a gap at positive minimum progress. -/
def horizon (gap progress : Rat) := (gap / progress).ceil.toNat

private theorem covered {gap progress : Rat} (hp : 0 < progress) {n : Nat}
    (late : horizon gap progress ≤ n) : gap ≤ (n : Rat) * progress := by
  rw [horizon,Int.toNat_le,Rat.ceil_le_iff,Rat.intCast_natCast] at late
  rw [← Rat.not_lt,← Rat.lt_div_iff hp,Rat.not_lt]
  exact late

/-- The decrease required outside a tolerance may depend on that tolerance.
The second condition requires each positive error band to be invariant. -/
structure Progress (error : S → Rat) (gain : Rat → Rat) : Prop where
  positive : ∀ ε, 0 < ε → 0 < gain ε
  stable : ∀ ε, 0 < ε → ∀ s, error s ≤ ε → error (step s) ≤ ε
  drop : ∀ ε, 0 < ε → ∀ s, ε < error s → error (step s) ≤ error s - gain ε

/-- For any initial state the error stays below each positive tolerance from
the computed deadline onward. Use a nonnegative error such as the larger of
the absolute price and balance deviations to obtain joint convergence. -/
theorem converge {error : S → Rat} {gain : Rat → Rat}
    (cert : Progress step error gain) {ε : Rat} (pos : 0 < ε)
    {n : Nat} (late : horizon (error start - ε) (gain ε) ≤ n) :
    error (after step start n) ≤ ε := by
  have aux (k : Nat) : error (after step start k) ≤ ε ∨
      error (after step start k) ≤ error start - (k : Rat) * gain ε := by
    induction k with
    | zero => simp; grind
    | succ k ih =>
      rw [after_succ,Rat.natCast_add]
      by_cases small : error (after step start k) ≤ ε
      · exact .inl (cert.stable ε pos _ small)
      · have := cert.drop ε pos _ (Rat.not_le.mp small)
        grind
  have := covered (cert.positive ε pos) late
  specialize aux n
  grind

/-- Positive drift eventually puts the measured value at or above any
threshold. Negate the observable to check downward divergence. -/
theorem diverge (value : S → Rat) {drift : Rat} (hp : 0 < drift)
    (grows : ∀ s, value s + drift ≤ value (step s))
    (threshold : Rat) {n : Nat} (late : horizon (threshold - value start) drift ≤ n) :
    threshold ≤ value (after step start n) := by
  have aux (k : Nat) : value start + (k : Rat) * drift ≤ value (after step start k) := by
    induction k with
    | zero => simp; grind
    | succ k ih =>
      have := grows (after step start k)
      rw [after_succ,Rat.natCast_add]
      grind
  have := covered hp late
  specialize aux n
  grind

variable [DecidableEq S] [Hashable S]

/-- A first repeat at consecutive rounds is a fixed point. A longer period
indicates oscillation. A cutoff gives no verdict on long-term behavior. -/
def classify (budget : Nat) : Orbit.Result S Empty :=
  Orbit.scan (fun s => .ok (step s)) start budget

omit [DecidableEq S] [Hashable S] in
private theorem exact_after (n : Nat) :
    Orbit.after (fun s => (Except.ok (ε := Empty) (step s))) start n =
      .ok (after step start n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Orbit.after,ih]; rfl

/-- Once two consecutive states agree, the same state persists at every
later round. -/
theorem stationary {i budget : Nat} {s : S}
    (cycle : classify step start budget = .cycle i (i+1) s) (extra : Nat) :
    after step start (i + extra) = s := by
  have spec := Orbit.scan_spec (fun x => Except.ok (ε := Empty) (step x)) start budget
  unfold classify at cycle
  rw [cycle] at spec
  have a := spec.2.2.1
  have b := spec.2.2.2.1
  rw [exact_after] at a b
  have hit := Except.ok.inj a
  have same := Except.ok.inj b
  rw [after_succ, hit] at same
  induction extra with
  | zero => exact hit
  | succ n ih => rw [← Nat.add_assoc,after_succ,ih,same]

/-- A detected period longer than one rules out eventual constancy.
This is a statement about the entire state, including any hidden fields. -/
theorem oscillates {i j budget : Nat} {s : S}
    (cycle : classify step start budget = .cycle i j s) (period : i+1 < j)
    (cut : Nat) : ∃ n, cut ≤ n ∧ after step start n ≠ after step start (n+1) := by
  let next := fun x => Except.ok (ε := Empty) (step x)
  have h : Orbit.scan next start budget = .cycle i j s := cycle
  have spec := Orbit.scan_spec next start budget
  rw [h] at spec
  have diff : after step start i ≠ after step start (i+1) := by
    intro equal
    have eq := exact_after step start i
    rw [equal] at eq
    have bad := spec.2.2.2.2 i (i+1) (by omega) period _ eq (exact_after step start (i+1))
    omega
  induction cut with
  | zero => exact ⟨i,Nat.zero_le _,diff⟩
  | succ k ih =>
    obtain ⟨n,le,change⟩ := ih
    by_cases old : n < i
    · exact ⟨i,by omega,diff⟩
    obtain ⟨d,rfl⟩ := Nat.le.dest (Nat.le_of_not_gt old)
    have repeats (a : Nat) : after step start (i+a) = after step start (j+a) := by
      have r := Orbit.periodic next start h a
      unfold next at r
      rw [exact_after,exact_after] at r
      exact Except.ok.inj r
    exact ⟨j+d,by omega,by rw [← repeats d,Nat.add_assoc j,← repeats (d+1),← Nat.add_assoc]; exact change⟩

/-- Dampen an excess amount x by x/(1+x). Negative excess resets to zero.
The multiplier approaches one near zero. -/
def damp (x : Rat) : Rat := max x 0 / (1 + max x 0)

/-- Couple two nonnegative excesses by swapping their damped values.
The pair represents amounts above the desired price and balance. -/
def cross (x : Rat × Rat) : Rat × Rat := (damp x.2,damp x.1)

/-- Largest absolute deviation. Both coordinates are nonnegative after one step. -/
def excess (x : Rat × Rat) := max (max x.1 (-x.1)) (max x.2 (-x.2))

theorem damp_nonneg (a : Rat) : 0 ≤ damp a := by
  unfold damp
  rw [← Rat.not_lt,Rat.div_lt_iff (show 0 < 1 + max a 0 by grind)]
  grind

private theorem damp_le {x r : Rat} (h : x ≤ r) (p : 0 ≤ r) : damp x ≤ damp r := by
  unfold damp
  rw [show max r 0 = r by grind]
  have a : 0 < 1 + max x 0 := by grind
  have b : 0 < 1 + r := by grind
  rw [← Rat.not_lt,Rat.div_lt_iff b,← Rat.mul_lt_mul_right a,Rat.mul_assoc,Rat.mul_comm (1 + r),← Rat.mul_assoc,
    Rat.div_mul_cancel (Rat.ne_of_gt a)]
  grind

private theorem cross_bound (x : Rat × Rat) :
    excess (cross x) ≤ damp (excess x) := by
  have a := damp_le (x := x.1) (r := excess x) (by unfold excess; grind) (by unfold excess; grind)
  have b := damp_le (x := x.2) (r := excess x) (by unfold excess; grind) (by unfold excess; grind)
  have := damp_nonneg x.1
  have := damp_nonneg x.2
  change max (max (damp x.2) (-damp x.2)) (max (damp x.1) (-damp x.1)) ≤ damp (excess x)
  grind

/-- A nonlinear example where convergence holds without a fixed factor
strictly below one. The progress at tolerance ε is ε times ε/(1+ε). -/
theorem cross_progress : Progress cross excess (fun ε => ε * damp ε) := by
  have identity (r : Rat) (hr : 0 ≤ r) : damp r = r - r * damp r := by
    have pos : 0 < 1 + r := by grind
    unfold damp
    rw [show max r 0 = r by grind]
    have := Rat.div_mul_cancel (a := r) (Rat.ne_of_gt pos)
    grind
  constructor
  · intro ε pos
    apply Rat.mul_pos pos
    unfold damp
    rw [show max ε 0 = ε by grind,Rat.lt_div_iff (by grind : 0 < 1 + ε)]
    grind
  · intro ε pos x h
    have a := cross_bound x
    have b := damp_le h (Rat.le_of_lt pos)
    have c := Rat.mul_nonneg (Rat.le_of_lt pos) (damp_nonneg ε)
    have := identity ε (Rat.le_of_lt pos)
    grind
  · intro ε pos x h
    have a := cross_bound x
    have b := Rat.mul_le_mul_of_nonneg_left
      (damp_le (Rat.le_of_lt h) (by grind)) (Rat.le_of_lt pos)
    have c := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h) (damp_nonneg (excess x))
    have := identity (excess x) (by grind)
    grind


/-- No single factor below one bounds this damping rule at all scales. -/
theorem damp_no_factor (q : Rat) (lt : q < 1) :
    ∃ x, 0 < x ∧ q*x < damp x := by
  refine ⟨1-q,by grind,?_⟩
  have p : 0 < 1-q := by grind
  have h := Rat.mul_lt_mul_of_pos_right lt p
  unfold damp
  rw [show max (1-q) 0 = 1-q by grind,Rat.lt_div_iff (show 0 < 1+(1-q) by grind)]
  have := Rat.mul_lt_mul_of_pos_right (show q * (1+(1-q)) < 1 by grind) p
  grind

end Gamelib.MarketDynamics
