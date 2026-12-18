import Gamelib.Simulation.MetaDynamics
import Gamelib.Core.Tickets.Count
import Gamelib.Verification.Orbit.Basic

/-! Forecast strategy counts on a fixed population grid with a transition budget. -/

namespace Gamelib

/-- A fixed number of players choosing between two strategies. -/
structure Population where
  size : Nat
  positive : 0 < size := by decide

namespace Population
variable (p : Population)

/-- Number choosing the strategy labeled true, including zero and the entire population. -/
abbrev Count := Fin (p.size + 1)

/-- Validate a measured count before forecasting. Direct numeric literals
of type `p.Count` use the modular arithmetic of `Fin`. -/
def count? (n : Nat) : Option p.Count :=
  if h : n ≤ p.size then some ⟨n,Nat.lt_succ_of_le h⟩ else none

theorem count?_iff (n : Nat) (count : p.Count) :
    p.count? n = some count ↔ count.val = n := by
  unfold count?
  split
  · simp [Fin.ext_iff,eq_comm]
  · have := count.isLt
    simp
    omega

/-- Use ticket counts for the current distribution. -/
def mix (n : p.Count) : Distribution Bool :=
  ⟨[(true,n.val),(false,p.size - n.val)],by simp; have := p.positive; omega⟩

variable (model : MetaDynamics Bool)

/-- Expected count before assigning whole players. -/
def expected (n : p.Count) : Rat :=
  (model.step (p.mix n)).probability id * p.size

private theorem bounds (n : p.Count) :
    0 ≤ p.expected model n ∧ p.expected model n ≤ p.size := by
  obtain ⟨lo,hi⟩ := Distribution.probability_bounds id (model.step (p.mix n))
  exact ⟨Rat.mul_nonneg lo Rat.natCast_nonneg,by
    simpa only [expected,Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hi
      (Rat.natCast_nonneg (a := p.size))⟩

/-- Round the expected count down each round. The remaining players choose false.
This deterministic update can diverge from the full distribution after rounding. -/
def step (n : p.Count) : p.Count :=
  let x := p.expected model n
  ⟨x.floor.toNat,by
    have le : x.floor ≤ (p.size : Int) := by
      apply Rat.intCast_le_intCast.mp
      rw [Rat.intCast_natCast]
      exact Rat.le_trans (Rat.floor_le _) (p.bounds model n).2
    omega⟩

/-- The one-step rounding error is less than one player. -/
theorem step_error (n : p.Count) :
    let count : Rat := (p.step model n).val
    count ≤ p.expected model n ∧ p.expected model n < count + 1 := by
  let x := p.expected model n
  have pos : 0 ≤ x.floor := Rat.le_floor_iff.mpr (by simpa using (p.bounds model n).1)
  change (x.floor.toNat : Rat) ≤ x ∧ x < (x.floor.toNat : Rat) + 1
  rw [← Rat.intCast_natCast,Int.toNat_of_nonneg pos]
  exact ⟨Rat.floor_le x,by simpa [Rat.intCast_add] using Rat.lt_floor_add_one x⟩

private def transition (n : p.Count) : Except Empty p.Count := .ok (p.step model n)

/-- Cache up to `budget` rounds. Repeated counts determine a cycle, so later
lookups can skip whole periods. Without a repeat, later queries return none. -/
def forecast (start : p.Count) (budget : Nat) :=
  Orbit.prepare (p.transition model) start budget

/-- A cached answer, including one beyond the budget, agrees with repeated updates. -/
theorem forecast_correct (start : p.Count) (budget rounds : Nat) {result : Except Empty p.Count}
    (found : (p.forecast model start budget).get? rounds = some result) :
    result = .ok (Nat.repeat (p.step model) rounds start) := by
  have direct : Orbit.after (p.transition model) start rounds =
      .ok (Nat.repeat (p.step model) rounds start) := by
    clear found
    induction rounds with
    | zero => rfl
    | succ n ih => rw [Orbit.after,ih]; rfl
  rw [forecast,Orbit.get?_spec,direct] at found
  split at found
  · split at found <;> simp_all
  · exact (Option.some.inj found).symm

end Population
end Gamelib
