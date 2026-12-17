import Gamelib.Simulation.Dynamics.Basic
import Gamelib.Time.Order
import Gamelib.Time.Spacetime.Basic

namespace Gamelib

/-- For a system that accepts exactly the inputs at or after its clock and
advances to each input time, check replay acceptance without computing any transitions. -/
theorem System.runFrom_isSome_iff_checkFrom {S A E : Type} (m : System S (Timed Nat A) E)
    (clock : S → Nat)
    (enabled : ∀ s i, (m.step s i).isSome ↔ clock s ≤ i.atTime)
    (advance : ∀ {s i out}, m.step s i = some out → clock out.state = i.atTime)
    (s : S) (xs : Timeline Nat A) :
    (m.runFrom s xs).isSome ↔
      TimeOrder.checkFrom Timed.atTime (clock s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [runFrom,TimeOrder.checkFrom,Bool.and_eq_true,decide_eq_true_eq,← enabled]
    cases h : m.step s i with
    | none => simp
    | some out =>
      rw [← advance h,← ih]
      cases ht : m.runFrom out.state xs <;> simp [ht]

/-- For a system that accepts exactly the inputs at or after its clock and
advances to each input time, replay succeeds exactly in chronological order. -/
theorem System.runFrom_timed_iff {S A E : Type} (m : System S (Timed Nat A) E)
    (clock : S → Nat)
    (enabled : ∀ s i, (m.step s i).isSome ↔ clock s ≤ i.atTime)
    (advance : ∀ {s i out}, m.step s i = some out → clock out.state = i.atTime)
    (s : S) (xs : Timeline Nat A) :
    (m.runFrom s xs).isSome ↔
      (∀ i ∈ xs, clock s ≤ i.atTime) ∧ xs.Pairwise (fun a b => a.atTime ≤ b.atTime) := by
  rw [m.runFrom_isSome_iff_checkFrom clock enabled advance,TimeOrder.checkFrom_iff]

end Gamelib
