/-! Test a two-currency economy for a bound on combined circulating value. -/

namespace Gamelib

/-- Measure both currencies in a common value unit. A column gives the amounts
retained and converted per unit of one input. Add both inflows after conversion. -/
structure EconomyStability where
  keepA : Rat
  toB : Rat
  keepB : Rat
  toA : Rat
  mintA : Rat
  mintB : Rat
  valid : 0 ≤ keepA ∧ 0 ≤ toB ∧ 0 ≤ keepB ∧ 0 ≤ toA ∧ 0 ≤ mintA ∧ 0 ≤ mintB :=
    by decide +kernel

namespace EconomyStability
variable (e : EconomyStability)

/-- Simultaneous conversion prevents spending newly minted value in the same round. -/
def step (s : Rat × Rat) : Rat × Rat :=
  (s.1 * e.keepA + s.2 * e.toA + e.mintA, s.2 * e.keepB + s.1 * e.toB + e.mintB)

def advance (s : Rat × Rat) (rounds : Nat) := Nat.repeat e.step rounds s

/-- A certificate for the whole nonnegative region of combined value at most
`cap`. Test the two extreme portfolios with all value in a single currency. -/
def stable (cap : Rat) : Bool :=
  0 ≤ cap && cap * (e.keepA + e.toB) + e.mintA + e.mintB ≤ cap &&
    cap * (e.keepB + e.toA) + e.mintA + e.mintB ≤ cap

def Within (cap : Rat) (s : Rat × Rat) : Prop :=
  0 ≤ s.1 ∧ 0 ≤ s.2 ∧ s.1 + s.2 ≤ cap

/-- The two extreme checks are necessary and sufficient for one-step invariance. -/
theorem stable_iff (cap : Rat) :
    e.stable cap ↔ 0 ≤ cap ∧ ∀ s, Within cap s → Within cap (e.step s) := by
  simp only [stable,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨pos,a⟩,b⟩
    refine ⟨pos,?_⟩
    rintro ⟨x,y⟩ ⟨hx,hy,total⟩
    obtain ⟨ka,ab,kb,ba,ma,mb⟩ := e.valid
    simp only [Within,step]
    dsimp only at hx hy total
    refine ⟨Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg hx ka) (Rat.mul_nonneg hy ba)) ma,
      Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg hy kb) (Rat.mul_nonneg hx ab)) mb,?_⟩
    rcases (Rat.le_total (a := e.keepA + e.toB) (b := e.keepB + e.toA)) with le | le
    · have := Rat.mul_le_mul_of_nonneg_left le hx
      have := Rat.mul_le_mul_of_nonneg_right total (Rat.add_nonneg kb ba)
      grind
    · have := Rat.mul_le_mul_of_nonneg_left le hy
      have := Rat.mul_le_mul_of_nonneg_right total (Rat.add_nonneg ka ab)
      grind
  · rintro ⟨pos,all⟩
    have a := (all (cap,0) (by simp [Within,pos,Rat.add_zero])).2.2
    have b := (all (0,cap) (by simp [Within,pos,Rat.zero_add])).2.2
    simp only [step] at a b
    grind

theorem advance_within {cap : Rat} {s : Rat × Rat} (ok : e.stable cap)
    (start : Within cap s) (rounds : Nat) : Within cap (e.advance s rounds) := by
  induction rounds with
  | zero => exact start
  | succ n ih => exact ((e.stable_iff cap).mp ok).2 _ ih

end EconomyStability
end Gamelib
