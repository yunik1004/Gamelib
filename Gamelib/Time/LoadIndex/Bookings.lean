import Gamelib.Time.LoadIndex.Basic
import Gamelib.Time.Capacity.Calendar

namespace Gamelib.LoadIndex

variable {idx : LoadIndex} {f : Nat → Nat}
variable {T I : Type} [DecidableEq I] (c : Capacity T) (owner : I)
  (bs : List (Booking I T))

/-- Add one owner's weighted bookings to an existing index. Keep its horizon. -/
def addBookings (idx : LoadIndex) (c : Capacity T) (owner : I) (bs : List (Booking I T)) : LoadIndex :=
  bs.foldl (fun acc b => if b.owner == owner then acc.add b.slot (c.cost b.task) else acc) idx

/-- Index one owner's weighted bookings for repeated additions and queries. -/
def build (stop : Nat) : LoadIndex :=
  (empty stop).addBookings c owner bs

@[simp] theorem addBookings_stop (idx : LoadIndex) :
    (idx.addBookings c owner bs).stop = idx.stop := by
  induction bs generalizing idx with
  | nil => rfl
  | cons b bs ih =>
    unfold addBookings at *
    rw [List.foldl_cons,ih]
    split <;> simp

theorem Represents.addBookings (rep : idx.Represents f) :
    (idx.addBookings c owner bs).Represents (fun t => f t + c.loadAt owner bs t) := by
  unfold LoadIndex.addBookings
  induction bs generalizing idx f with
  | nil => simpa [Capacity.loadAt,Capacity.activeAt,Capacity.load] using rep
  | cons b bs ih =>
    simp only [List.foldl_cons]
    by_cases hit : b.owner = owner
    · rw [ite_eq_left (beq_iff_eq.mpr hit)]
      have ok := ih (rep.add b.slot (c.cost b.task))
      apply ok.congr
      intro t _
      cases h : b.slot.active t <;>
        simp [Capacity.loadAt,Capacity.activeAt,Capacity.load,hit,h,Nat.add_assoc]
    · simpa [hit,Capacity.loadAt,Capacity.activeAt,Capacity.load] using ih rep

theorem addBookings_append (idx : LoadIndex) (rest : List (Booking I T)) :
    idx.addBookings c owner (bs ++ rest) = (idx.addBookings c owner bs).addBookings c owner rest :=
  List.foldl_append

theorem build_append (stop : Nat) (rest : List (Booking I T)) :
    build c owner (bs ++ rest) stop = (build c owner bs stop).addBookings c owner rest :=
  addBookings_append c owner bs (empty stop) rest

@[simp] theorem build_stop (stop : Nat) : (build c owner bs stop).stop = stop :=
  addBookings_stop c owner bs (empty stop)

theorem build_represents (stop : Nat) :
    (build c owner bs stop).Represents (c.loadAt owner bs) := by
  exact ((empty_represents stop).addBookings c owner bs).congr (by simp)

end Gamelib.LoadIndex
