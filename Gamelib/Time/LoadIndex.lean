import Gamelib.Time.LoadIndex.Basic
import Gamelib.Time.LoadIndex.Bookings
import Gamelib.Time.LoadIndex.Peak
import Gamelib.Time.Capacity.Excess

namespace Gamelib.LoadIndex

variable {idx : LoadIndex}
variable {T I : Type} [DecidableEq I] (c : Capacity T) (owner : I)
  (bs : List (Booking I T))

/-- A clipped query drops an excess exactly when its tick falls outside the index. -/
theorem Represents.firstExcess_filter (h : idx.Represents (c.loadAt owner bs)) (w : Window)
    (limit : Nat) :
    idx.firstExcess w limit =
      (c.firstExcess owner bs w limit).filter fun row => row.1 < idx.stop := by
  have left := h.firstExcess_spec w limit
  have right := c.firstExcess_spec owner bs w limit
  cases l : idx.firstExcess w limit with
  | none =>
    rw [l] at left
    cases r : c.firstExcess owner bs w limit with
    | none => rfl
    | some pair =>
      obtain ⟨t,v⟩ := pair
      rw [r] at right
      obtain ⟨on,rfl,high,_⟩ := right
      have out : ¬ t < idx.stop := fun lt => Nat.not_le.mpr high (left t lt on)
      simp [Option.filter,out]
  | some row =>
    obtain ⟨t,v⟩ := row
    rw [l] at left
    obtain ⟨inside,on,rfl,high,prior⟩ := left
    cases r : c.firstExcess owner bs w limit with
    | none =>
      rw [r] at right
      exact False.elim (Nat.not_le.mpr high (right t on))
    | some pair =>
      obtain ⟨u,k⟩ := pair
      rw [r] at right
      obtain ⟨live,rfl,big,earlier⟩ := right
      have eq : t = u := Nat.le_antisymm
        (Nat.le_of_not_gt fun lt => Nat.not_le.mpr big (prior u lt live))
        (Nat.le_of_not_gt fun lt => Nat.not_le.mpr high (earlier t lt on))
      subst u
      simp [Option.filter,inside]

/-- A fully covered query gives the same tick and load as the original calendar. -/
theorem Represents.firstExcess_eq (h : idx.Represents (c.loadAt owner bs)) (w : Window)
    (limit : Nat) (inside : w.stop ≤ idx.stop) :
    idx.firstExcess w limit = c.firstExcess owner bs w limit := by
  rw [h.firstExcess_filter c owner bs w limit]
  have spec := c.firstExcess_spec owner bs w limit
  cases r : c.firstExcess owner bs w limit with
  | none => rfl
  | some row =>
    obtain ⟨t,v⟩ := row
    rw [r] at spec
    have on := spec.1
    simp [Window.active] at on
    have live : t < idx.stop := by omega
    simp [Option.filter,live]

end Gamelib.LoadIndex
