import Gamelib.Time.Capacity

namespace GamelibTest.Capacity
open Gamelib

private def voices : Gamelib.Capacity Nat := { limit := 2 }
private def tasks : List (Booking Bool Nat) :=
  [⟨true,8,⟨0,5,by decide⟩⟩,⟨true,4,⟨3,10,by decide⟩⟩,⟨true,3,⟨4,5,by decide⟩⟩,
   ⟨true,7,⟨5,15,by decide⟩⟩,⟨false,9,⟨4,20,by decide⟩⟩]

#guard voices.overloads true tasks == [4]
#guard voices.overloads false tasks == []
#guard voices.overloads true [] == []
#guard voices.select (Gamelib.Capacity.activeAt true tasks 4) == [8,4]
#guard voices.select (Gamelib.Capacity.activeAt true tasks 4) [ascending id] == [3,4]
#guard voices.select (Gamelib.Capacity.activeAt true tasks 5) == [4,7]
#guard Gamelib.Capacity.activeAt true tasks 15 == []
example : ∀ t, voices.load (Gamelib.Capacity.activeAt false tasks t) ≤ voices.limit :=
  (voices.overloads_iff false tasks).mp (by decide)

private def budget : Gamelib.Capacity Nat := ⟨10,id⟩
#guard budget.select [6,5,4,2] == [6,4]
#guard budget.select [11,0,9] == [0,9]
#guard budget.overloads true tasks == [3,4,5]
#guard budget.overloads false [⟨false,11,⟨500000000,900000000,by decide⟩⟩] == [500000000]

end GamelibTest.Capacity
