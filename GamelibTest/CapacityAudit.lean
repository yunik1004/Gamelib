import Gamelib.Time.Capacity.Audit

open Gamelib Gamelib.Capacity

-- The later failure comes first in the booking list. One key occurs twice.
private def rows : List (Booking Bool Nat) :=
  [⟨true,7,⟨8,12,by decide⟩⟩,⟨false,9,⟨0,20,by decide⟩⟩,
   ⟨true,2,⟨2,5,by decide⟩⟩,⟨true,2,⟨2,4,by decide⟩⟩]

private def pass (xs : List Nat) := xs != [7] && xs != [2,2]

#guard firstFailureAfter? true rows pass 0 == some 2
#guard firstFailureAfter? true rows pass 3 == some 3
#guard firstFailureAfter? true rows pass 4 == some 8
#guard firstFailureAfter? true rows pass 12 == none
#guard firstFailureAfter? true rows (!·.isEmpty) 8 == some 12
#guard firstFailureDuring? true rows pass ⟨4,8,by decide⟩ == none
#guard firstFailureDuring? true rows pass ⟨3,4,by decide⟩ == some 3
#guard firstFailureDuring? true rows pass ⟨4,9,by decide⟩ == some 8
#guard firstFailureDuring? true rows (!·.isEmpty) ⟨2,5,by decide⟩ == none
#guard firstFailureDuring? true rows (!·.isEmpty) ⟨2,6,by decide⟩ == some 5
#guard firstFailureAfter? true ([] : List (Booking Bool Nat)) (!·.isEmpty) (10^30) == some (10^30)

private def compare (xs : List (Booking Bool Nat)) (ok : List Nat → Bool) :=
  (List.range 14).all fun start =>
    (List.range 15).all fun n =>
      let w : Window := ⟨start,start+n+1,by omega⟩
      firstFailureDuring? true xs ok w ==
        (List.range' start (n+1)).find? fun t => !ok (activeAt true xs t)

#guard compare rows pass
#guard compare rows.reverse (!·.isEmpty)

example (w : Window) (stop : Nat) :
    (firstFailureDuring? true rows pass w).any (· < stop) ↔
      ∃ t < stop, w.active t ∧ pass (activeAt true rows t) = false :=
  (firstFailureDuring_first true rows pass w).before stop
