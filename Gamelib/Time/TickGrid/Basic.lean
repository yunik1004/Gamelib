import Gamelib.Time.Spacetime.Basic

/-! Convert between absolute rational times and exact nonnegative tick offsets. -/

namespace Gamelib

/-- Tick zero occurs at `origin`. The rate counts ticks per unit of time. -/
structure TickGrid where
  origin : Rat
  rate : Rat
  positive : 0 < rate := by decide +kernel
  deriving Repr, DecidableEq

namespace TickGrid
variable (g : TickGrid)

/-- Absolute time at a given tick. -/
def timeAt (tick : Nat) : Rat := g.origin + tick / g.rate

/-- Reject times before the origin and times between ticks. -/
def tick? (t : Rat) : Option Nat :=
  let n := ((t - g.origin) * g.rate).floor.toNat
  if g.timeAt n = t then some n else none

theorem timeAt_le_iff (m n : Nat) : g.timeAt m ≤ g.timeAt n ↔ m ≤ n := by
  rw [timeAt,timeAt,Rat.add_le_add_left,← Rat.not_lt,Rat.div_lt_iff g.positive,
    Rat.div_mul_cancel (Rat.ne_of_gt g.positive),Rat.not_lt,Rat.natCast_le_natCast]

private theorem scaled (n : Nat) : (g.timeAt n - g.origin) * g.rate = n := by
  rw [show g.timeAt n - g.origin = n / g.rate by unfold timeAt; grind,
    Rat.div_mul_cancel (Rat.ne_of_gt g.positive)]

@[simp] theorem tick?_timeAt (n : Nat) : g.tick? (g.timeAt n) = some n := by
  simp [tick?,scaled,← Rat.intCast_natCast,Rat.floor_intCast]

theorem tick?_eq_some_iff (t : Rat) (n : Nat) :
    g.tick? t = some n ↔ g.timeAt n = t := by
  constructor
  · simp only [tick?]
    split <;> grind
  · rintro rfl
    exact g.tick?_timeAt n

/-- A time is representable exactly when its offset spans a whole number of ticks. -/
theorem tick?_isSome_iff (t : Rat) :
    (g.tick? t).isSome ↔ ∃ n : Nat, (t - g.origin) * g.rate = (n : Rat) := by
  simp only [Option.isSome_iff_exists,tick?_eq_some_iff]
  refine exists_congr fun n => ⟨?_,?_⟩
  · rintro rfl
    exact g.scaled n
  · intro eq
    rw [timeAt,← eq,Rat.mul_div_cancel (Rat.ne_of_gt g.positive)]
    grind

/-- Use a positive whole number of ticks per time unit. -/
def ofNat (origin : Rat) (rate : Nat) (positive : 0 < rate := by decide) : TickGrid :=
  ⟨origin,rate,Rat.natCast_pos.mpr positive⟩

/-- For an integer rate, the reduced denominator of the offset must divide the rate. -/
theorem tick?_ofNat_iff (origin t : Rat) (rate : Nat) (positive : 0 < rate) :
    ((ofNat origin rate positive).tick? t).isSome ↔
      origin ≤ t ∧ (t - origin).den ∣ rate := by
  rw [tick?_isSome_iff]
  change (∃ n : Nat, (t - origin) * (rate : Rat) = n) ↔ _
  constructor
  · rintro ⟨n,eq⟩
    have pos := Rat.natCast_pos.mpr positive
    have offset : t - origin = (n : Rat) / rate := by
      rw [← eq,Rat.mul_div_cancel (Rat.ne_of_gt pos)]
    constructor
    · have nonneg : ¬ (n : Rat) / rate < 0 := by
        rw [Rat.div_lt_iff pos,Rat.zero_mul,Rat.not_lt]
        exact Rat.natCast_nonneg
      grind
    · rw [offset,← Rat.intCast_natCast n,← Rat.mkRat_eq_div,Rat.den_mkRat,
        ite_eq_right (Nat.ne_of_gt positive)]
      exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  · rintro ⟨le,k,rfl⟩
    let q := t - origin
    have num : 0 ≤ q.num := Rat.num_nonneg.mpr (by unfold q; grind)
    have scaled : q * (q.den : Rat) = q.num := by
      have den := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
      have div := Rat.mkRat_self q
      rw [Rat.mkRat_eq_div] at div
      have eq := Rat.div_mul_cancel (a := q.num) (Rat.ne_of_gt den)
      rwa [div] at eq
    refine ⟨q.num.toNat * k,?_⟩
    change q * ((q.den * k : Nat) : Rat) = _
    rw [Rat.natCast_mul,Rat.natCast_mul,← Rat.mul_assoc,scaled,
      ← Rat.intCast_natCast q.num.toNat,Int.toNat_of_nonneg num]

end TickGrid
end Gamelib
