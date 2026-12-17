import Gamelib.Time.BookingSearch

/-! Apply chronological assignment search to notice placements. -/

namespace Gamelib.LayoutSearch

variable {I T C : Type} (clear : Booking I T × C → Booking I T × C → Bool)
  (choices : Booking I T → List (Booking I T × C)) (items : List (Booking I T))

/-- Select a plan in option order. Compiled search tries the row heads together first. -/
def place (_bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  BookingSearch.place clear choices items _bound

/-- Return the same plan or conflict as the ordinary assignment search. -/
def placeOrConflict (_bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  BookingSearch.placeOrConflict clear choices items _bound

/-- Isolate a failing sublist using the same prepared choices throughout. -/
def conflict (_bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  BookingSearch.conflict clear choices items _bound

end Gamelib.LayoutSearch
