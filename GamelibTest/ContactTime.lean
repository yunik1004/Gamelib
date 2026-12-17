import Gamelib.Physics.ContactTime

namespace GamelibTest.ContactTime
open Gamelib

-- A body falls from height 2 with acceleration -2. Contact occurs at √2.
private def fall : Quadratic := ⟨-1,0,2⟩
#guard fall.firstNonpositive 2 == some (2,2)
#guard fall.contactWindow 2 0 == some (0,2)
#guard fall.contactWindow 2 12 == some (181/128,2897/2048)
#guard fall.contactWindow (181/128) 12 == none
#guard (fall.contactWindow (2897/2048) 12).isSome

example (bits : Nat) {lo hi : Rat} (hit : fall.contactWindow 2 bits = some (lo,hi)) :
    lo ≤ hi ∧ hi*hi ≥ 2 ∧ (hi-lo) * 2^bits ≤ 2 := by
  obtain ⟨_,ordered,_,touch,_,width⟩ := fall.contactWindow_spec hit
  unfold fall Quadratic.value at touch
  exact ⟨ordered,by grind,width⟩

#guard (fall.contactWindow 2 100).any fun (lo,hi) =>
  lo*lo < 2 && 2 < hi*hi && (hi-lo)*2^100 == 2

-- Endpoint samples alone miss both the isolated tangent and the brief overlap.
#guard (Quadratic.mk 1 (-2) 1).contactWindow 4 7 == some (127/128,1)
#guard (Quadratic.mk 1 (-4) 3).contactWindow 10 4 == some (7/8,1)
#guard (Quadratic.mk 1 (-2) (1001/1000)).contactWindow 4 7 == none

-- The last endpoint counts, including a fractional deadline.
#guard (Quadratic.mk 0 (-2) 1).contactWindow (1/2) 4 == some (15/32,1/2)
#guard (Quadratic.mk 0 (-2) 1).contactWindow (49/100) 4 == none
#guard (Quadratic.mk 0 0 0).contactWindow 0 7 == some (0,0)
#guard (Quadratic.mk 0 1 (-1)).contactWindow 2 7 == some (0,0)
#guard (Quadratic.mk 0 0 (-1)).contactWindow (-1/2) 0 == none
#guard fall.contactWindow 0 8 == none

end GamelibTest.ContactTime
