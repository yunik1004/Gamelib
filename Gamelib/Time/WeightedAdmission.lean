import Gamelib.Time.Admission.Selection
import Gamelib.Time.WeightedAdmission.Planning

/-! Compare maximum-score scheduling with maximum-count selection. -/

namespace Gamelib.Booking

/-- With one point per occurrence, the optimal score equals the largest feasible count.
Only bookings of the requested owner participate. -/
theorem scheduleWithin_unit_score {I T : Type} [DecidableEq I] (limit : Nat)
    (owner : I) (bookings : List (Booking I T)) :
    (scheduleWithin (fun _ => 1) limit owner bookings).score =
      Int.ofNat (Window.select Booking.slot limit (bookings.filter (·.owner == owner))).length := by
  let pool := bookings.filter (·.owner == owner)
  let count := fun _ : Booking I T => (1 : Int)
  have unit (xs : List (Booking I T)) : total count xs = Int.ofNat xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [total,count] at *; omega
  obtain ⟨⟨xs,sub,perm⟩,fits,score,best⟩ := scheduleWithin_optimal count limit owner bookings
  obtain ⟨inc,ok,maximal⟩ := Window.select_optimal Booking.slot limit pool
  apply Int.le_antisymm
  · have le := maximal xs sub (fits.perm perm.symm)
    rw [score,unit,← perm.length_eq]
    exact Int.ofNat_le.mpr le
  · rw [← unit]
    exact best _ inc ok

end Gamelib.Booking
