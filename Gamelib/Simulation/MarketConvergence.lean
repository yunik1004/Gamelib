import Gamelib.Core.Foundation.Sum
import Gamelib.Core.Memo

/-! Joint price and balance convergence under signed affine market updates. -/

namespace Gamelib

/-- Use distinct keys for prices and account balances. Each output is an
intercept plus a signed combination of opening values in caller-selected units. -/
structure LinearMarket (K : Type) where
  keys : List K
  distinct : keys.Nodup := by decide
  intercept : K → Rat
  weight : K → K → Rat

namespace LinearMarket
variable {K : Type} (m : LinearMarket K)

/-- One simultaneous repricing and settlement. The output index comes first. -/
def step (x : K → Rat) (j : K) :=
  m.intercept j + sumBy (fun i => m.weight j i * x i) m.keys

/-- Bound each coordinate deviation, including negative differences. -/
def close (x target : K → Rat) (radius : Rat) : Bool :=
  m.keys.all fun i => -radius ≤ x i - target i && x i - target i ≤ radius

/-- Check the proposed steady state and an upper bound on each absolute
row sum. This sufficient test permits negative feedback and cross effects. -/
def contracts (target : K → Rat) (q : Rat) : Bool :=
  0 ≤ q && q < 1 && m.keys.all fun j => m.step target j == target j &&
    sumBy (fun i => max (m.weight j i) (-m.weight j i)) m.keys ≤ q

private theorem scalar {a b w r : Rat} (lo : -r ≤ a-b) (hi : a-b ≤ r) :
    -(max w (-w) * r) ≤ w*a - w*b ∧ w*a - w*b ≤ max w (-w) * r := by
  by_cases h : 0 ≤ w
  · have := Rat.mul_le_mul_of_nonneg_left lo h
    have := Rat.mul_le_mul_of_nonneg_left hi h
    rw [show max w (-w) = w by grind]
    grind
  · have nn : 0 ≤ -w := by grind
    have := Rat.mul_le_mul_of_nonneg_left lo nn
    have := Rat.mul_le_mul_of_nonneg_left hi nn
    rw [show max w (-w) = -w by grind]
    grind

private theorem sum_bound (x t w : K → Rat) (ks : List K) {r : Rat}
    (h : ∀ i ∈ ks, -r ≤ x i - t i ∧ x i - t i ≤ r) :
    let d := sumBy (fun i => w i * x i) ks - sumBy (fun i => w i * t i) ks
    let b := sumBy (fun i => max (w i) (-w i)) ks * r
    (-b ≤ d ∧ d ≤ b) := by
  induction ks with
  | nil => simp; grind
  | cons i ks ih =>
    rw [List.forall_mem_cons] at h
    specialize ih h.2
    have pair := scalar (w := w i) h.1.1 h.1.2
    simp only [sumBy,List.map_cons,List.sum_cons,Rat.add_mul] at ih ⊢
    grind

theorem close_step {t x : K → Rat} {r q : Rat}
    (cert : m.contracts t q) (hr : 0 ≤ r) (hx : m.close x t r) :
    m.close (m.step x) t (q*r) := by
  simp only [contracts,close,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
    decide_eq_true_eq] at *
  intro j hj
  obtain ⟨fixed,le⟩ := cert.2 j hj
  have lim := Rat.mul_le_mul_of_nonneg_right le hr
  have pair := sum_bound x t (m.weight j) m.keys hx
  unfold step at fixed ⊢
  grind

@[noinline] private def next [DecidableEq K] (x : Memoized K Rat) : Memoized K Rat :=
  memoList m.keys (m.step x.run)

variable [DecidableEq K]

/-- Cache each price and balance once per round. -/
def advance (x : K → Rat) (rounds : Nat) : K → Rat :=
  (Nat.repeat m.next rounds ⟨x⟩).run

theorem decay {t x : K → Rat} {r q : Rat}
    (cert : m.contracts t q) (hr : 0 ≤ r) (hx : m.close x t r) (n : Nat) :
    m.close (m.advance x n) t (q^n*r) := by
  have h := cert
  simp only [contracts,Bool.and_eq_true,decide_eq_true_eq] at h
  induction n with
  | zero => simpa [advance,Nat.repeat] using hx
  | succ n ih =>
    rw [advance,Nat.repeat.eq_2,next,memoList_eq,Rat.pow_succ,Rat.mul_comm _ q,Rat.mul_assoc]
    exact m.close_step cert (Rat.mul_nonneg (Rat.pow_nonneg h.1.1) hr) ih

private theorem geo {q : Rat} (lo : 0 ≤ q) (hi : q < 1) (n : Nat) :
    (1 + (n : Rat)*(1-q)) * q^n ≤ 1 := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have h : (1 + ((n+1 : Nat) : Rat)*(1-q))*q ≤ 1 + (n : Rat)*(1-q) := by
      have nn : 0 ≤ (n : Rat) := Rat.natCast_nonneg
      have pos := Rat.mul_nonneg nn (show 0 ≤ 1-q by grind)
      have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hi) pos
      have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hi) (show 0 ≤ 1-q by grind)
      rw [Rat.natCast_add]
      grind
    rw [Rat.pow_succ,Rat.mul_comm (q^n),← Rat.mul_assoc]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (Rat.pow_nonneg lo)) ih

/-- A sufficient horizon for positive tolerance when the opening error fits
`r` and the certified factor is `q`. The geometric bound can pass sooner. -/
def horizon (r q ε : Rat) : Nat := (r / (ε*(1-q))).ceil.toNat

/-- Every later round stays within any requested positive tolerance. -/
theorem converge {t x : K → Rat} {r q ε : Rat}
    (cert : m.contracts t q) (hr : 0 ≤ r) (hx : m.close x t r) (tol : 0 < ε)
    {n : Nat} (late : horizon r q ε ≤ n) : m.close (m.advance x n) t ε := by
  have bound := m.decay cert hr hx n
  simp only [contracts,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨lo,hi⟩ := cert.1
  have den := Rat.mul_pos tol (show 0 < 1-q by grind)
  rw [horizon,Int.toNat_le,Rat.ceil_le_iff,Rat.intCast_natCast] at late
  have h : r ≤ (n : Rat) * (ε*(1-q)) := by
    rw [← Rat.not_lt, ← Rat.lt_div_iff den, Rat.not_lt]
    exact late
  have opening : r ≤ (1 + (n : Rat)*(1-q)) * ε := by grind
  have small := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left opening
    (Rat.pow_nonneg (n := n) lo))
    (show q^n * ((1 + (n : Rat)*(1-q)) * ε) ≤ ε by
      have := Rat.mul_le_mul_of_nonneg_right (geo lo hi n) (Rat.le_of_lt tol)
      grind)
  simp only [close,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at bound ⊢
  intro i hi
  specialize bound i hi
  grind

end LinearMarket
end Gamelib
