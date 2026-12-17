import Gamelib.Time.Capacity.Peak.Basic

namespace Gamelib

variable {I K : Type}

private def remaining (cut : Nat) (b : Booking I K) : Option (Booking I K) :=
  if h : cut < b.slot.stop then
    some ⟨b.owner,b.task,⟨b.slot.start-cut,b.slot.stop-cut,by have := b.slot.ordered; omega⟩⟩
  else none

/-- Resume bookings at tick zero of a new clock. Keep the part at and after
`cut`, including future bookings. -/
def Booking.suffixAt (cut : Nat) (bs : List (Booking I K)) :=
  bs.filterMap (remaining cut)

namespace Capacity
variable [DecidableEq I] (owner : I) (bs : List (Booking I K))

theorem activeAt_suffixAt (cut t : Nat) :
    activeAt owner (Booking.suffixAt cut bs) t = activeAt owner bs (cut+t) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [Booking.suffixAt,activeAt,Window.active] at ih ⊢
    rw [List.filterMap_cons,remaining]
    by_cases h : cut < b.slot.stop
    · rw [dite_eq_left h]
      simp [List.filter_cons,show b.slot.start-cut ≤ t ↔ b.slot.start ≤ cut+t by omega,
        show t < b.slot.stop-cut ↔ cut+t < b.slot.stop by omega] <;> split <;> simp [ih]
    · rw [dite_eq_right h]
      simp [show ¬ cut+t < b.slot.stop by omega,ih]

variable (pool : Capacity K)

/-- Earliest tick of maximum demand at or after the cut, on the original clock. -/
def peakTimeAfter (cut : Nat) :=
  cut + pool.peakTime owner (Booking.suffixAt cut bs)

/-- Maximum demand from the cut onward, including bookings already active. -/
def peakAfter (cut : Nat) :=
  pool.peak owner (Booking.suffixAt cut bs)

/-- Earliest peak tick on the original clock and weighted load from the cut onward. -/
def peakPointAfter (cut : Nat) :=
  let p := pool.peakPoint owner (Booking.suffixAt cut bs)
  (cut + p.1,p.2)

theorem peakPointAfter_eq (cut : Nat) :
    pool.peakPointAfter owner bs cut =
      (pool.peakTimeAfter owner bs cut,pool.peakAfter owner bs cut) := by
  rw [peakPointAfter,peakPoint_eq]
  rfl

theorem peakAfter_at (cut : Nat) :
    cut ≤ pool.peakTimeAfter owner bs cut ∧
    pool.loadAt owner bs (pool.peakTimeAfter owner bs cut) = pool.peakAfter owner bs cut := by
  refine ⟨Nat.le_add_right ..,?_⟩
  rw [peakAfter,peak,loadAt,loadAt,activeAt_suffixAt]
  rfl

theorem peakAfter_spec (cut t : Nat) (le : cut ≤ t) :
    pool.loadAt owner bs t ≤ pool.peakAfter owner bs cut ∧
    (pool.loadAt owner bs t = pool.peakAfter owner bs cut → pool.peakTimeAfter owner bs cut ≤ t) := by
  have h := pool.peak_spec owner (Booking.suffixAt cut bs) (t-cut)
  rw [loadAt,activeAt_suffixAt,show cut + (t-cut) = t by omega] at h
  exact ⟨h.1,fun eq => Nat.le_trans (Nat.add_le_add_left (h.2 eq) cut) (by omega)⟩

theorem peakAfter_le_iff (cut bound : Nat) :
    pool.peakAfter owner bs cut ≤ bound ↔
      ∀ t, cut ≤ t → pool.loadAt owner bs t ≤ bound := by
  refine ⟨fun le t h => Nat.le_trans (pool.peakAfter_spec owner bs cut t h).1 le, ?_⟩
  intro ok
  obtain ⟨after,eq⟩ := pool.peakAfter_at owner bs cut
  exact eq ▸ ok _ after

/-- A later cut only removes ticks from the range of the maximum. -/
theorem peakAfter_anti {a b : Nat} (le : a ≤ b) :
    pool.peakAfter owner bs b ≤ pool.peakAfter owner bs a :=
  (pool.peakAfter_le_iff owner bs b _).mpr fun t after =>
    (pool.peakAfter_spec owner bs a t (Nat.le_trans le after)).1

theorem peakAfter_sublist {xs ys : List (Booking I K)} (sub : xs.Sublist ys) (cut : Nat) :
    pool.peakAfter owner xs cut ≤ pool.peakAfter owner ys cut :=
  (pool.peakAfter_le_iff owner xs cut _).mpr fun t after =>
    Nat.le_trans (pool.loadAt_sublist owner sub t) (pool.peakAfter_spec owner ys cut t after).1

end Capacity
end Gamelib
