import Gamelib.Time.Schedule.Booking
import Gamelib.Time.Capacity.Admission
import Gamelib.Time.BookingIndex

/-! Sample active tasks in booking order and reuse a calendar index. -/

namespace Gamelib.Capacity

variable {T : Type} (c : Capacity T)
variable {I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

def boundaries :=
  (bookings.filter (·.owner == owner) |>.flatMap fun b => [b.slot.start,b.slot.stop]).eraseDups

/-- Prepare a lookup once when sampling multiple times on the same calendar. -/
def index : BookingIndex T := ⟨activeAt owner bookings⟩

theorem lookup_index : (index owner bookings).lookup = activeAt owner bookings := rfl

@[csimp] private theorem index_fast : @index = @BookingIndex.build := by
  funext T I inst owner bookings
  unfold index
  congr
  funext t
  exact (BookingIndex.lookup_build owner bookings t).symm

@[csimp] private theorem boundaries_fast : @boundaries = @BookingIndex.boundaries := by
  funext T I inst owner bookings
  exact (BookingIndex.boundaries_eq owner bookings).symm

def loadAt (t : Nat) := c.load (activeAt owner bookings t)

theorem loadAt_sublist {xs ys : List (Booking I T)} (sub : xs.Sublist ys) (t : Nat) :
    c.loadAt owner xs t ≤ c.loadAt owner ys t :=
  c.load_sublist (activeAt_sublist owner sub t)

theorem activeAt_stable {t u : Nat}
    (stable : ∀ n ∈ boundaries owner bookings, n ≤ t ↔ n ≤ u) :
    activeAt owner bookings t = activeAt owner bookings u := by
  unfold activeAt
  congr 1
  apply List.filter_congr
  intro b hb
  by_cases e : b.owner = owner
  · have lo := stable b.slot.start (by
      simp [boundaries]
      exact ⟨b,⟨hb,e⟩,Or.inl rfl⟩)
    have hi := stable b.slot.stop (by
      simp [boundaries]
      exact ⟨b,⟨hb,e⟩,Or.inr rfl⟩)
    simp [Window.active,e,lo,show t < b.slot.stop ↔ u < b.slot.stop by omega]
  · simp [beq_eq_false_iff_ne.mpr e]

end Gamelib.Capacity
