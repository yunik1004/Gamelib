import Gamelib.Time.FirstAt

/-! First matches, inclusive deadlines and delays at constant rates. -/

namespace Gamelib.Capacity

/-- A witness counts elapsed ticks. Absence rules out every finite duration. -/
def FirstTotal (total : Nat → Rat) (goal : Rat) : Option Nat → Prop
  | none => ∀ d, total d < goal
  | some d => goal ≤ total d ∧ ∀ k < d, total k < goal

/-- Whole ticks needed to gain at least the goal at a constant rate. -/
def delay? (rate goal : Rat) : Option Nat :=
  if goal ≤ 0 then some 0
  else if 0 < rate then some (goal / rate).ceil.toNat else none

theorem delay_spec (rate goal : Rat) :
    FirstTotal (fun d => (d : Rat) * rate) goal (delay? rate goal) := by
  unfold delay?
  split
  · rename_i h
    simp [FirstTotal,h]
  split
  · rename_i pos
    have iff (d : Nat) : (goal / rate).ceil.toNat ≤ d ↔ goal ≤ d * rate := by
      rw [Int.toNat_le,Rat.ceil_le_iff,Rat.intCast_natCast,← Rat.not_lt,
        Rat.lt_div_iff pos,Rat.not_lt]
    refine ⟨(iff _).mp (Nat.le_refl _),fun k lt => ?_⟩
    rw [← Rat.not_le,← iff]
    omega
  · rename_i need nonpos
    intro d
    have h := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp nonpos)
      (Rat.natCast_nonneg (a := d))
    simp only [Rat.mul_zero] at h
    grind

/-- A cumulative target is the first tick at which the total reaches the goal.
The total can fall below the goal again after that tick. -/
theorem firstTotal_iff {total : Nat → Rat} {goal : Rat} {result : Option Nat} :
    FirstTotal total goal result ↔ FirstAt (fun d => goal ≤ total d) result := by
  cases result <;> simp [FirstTotal,FirstAt,Rat.not_le]

theorem FirstTotal.by_deadline {total : Nat → Rat} {goal : Rat} {result : Option Nat}
    (h : FirstTotal total goal result) (bound : Nat) :
    result.any (· ≤ bound) ↔ ∃ d ≤ bound, goal ≤ total d :=
  (firstTotal_iff.mp h).by_deadline bound

theorem delay_first (r goal : Rat) :
    FirstAt (fun d : Nat => goal ≤ d * r) (delay? r goal) :=
  firstTotal_iff.mp (delay_spec r goal)

end Gamelib.Capacity
