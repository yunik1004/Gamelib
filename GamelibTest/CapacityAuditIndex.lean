import Gamelib.Time.Capacity.AuditIndex

open Gamelib Gamelib.Capacity

private def rows : List (Booking Bool Nat) :=
  [⟨true,7,⟨8,12,by decide⟩⟩,⟨false,9,⟨0,20,by decide⟩⟩,
   ⟨true,2,⟨2,5,by decide⟩⟩,⟨true,2,⟨2,4,by decide⟩⟩,
   ⟨true,5,⟨4,11,by decide⟩⟩]

private def idx := auditIndex true rows

#guard idx.lookup 2 == [2,2]
#guard idx.lookup 4 == [2,5]
#guard idx.lookup 9 == [7,5]
#guard idx.firstFailure? (!·.isEmpty) == some 0
#guard idx.firstFailureAfter? (!·.isEmpty) 2 == some 12
#guard idx.firstFailureAfter? (·.length < 2) 3 == some 3
#guard idx.firstFailureDuring? (·.length < 2) ⟨5,8,by decide⟩ == none
#guard idx.firstFailureDuring? (·.length < 2) ⟨5,9,by decide⟩ == some 8
#guard idx.firstFailureAfter? (!·.isEmpty) (10^30) == some (10^30)
#guard (auditIndex true ([] : List (Booking Bool Nat))).firstFailure? List.isEmpty == none

private def compare (plan : List (Booking Bool Nat)) :=
  let reader := auditIndex true plan
  (List.range 8).all fun mask =>
    let ok := fun xs : List Nat => mask.testBit xs.length
    reader.firstFailure? ok == firstFailure? true plan ok &&
    (List.range 14).reverse.all fun start =>
      reader.firstFailureAfter? ok start == firstFailureAfter? true plan ok start &&
      (List.range 14).all fun length =>
        let w : Window := ⟨start,start+length+1,by omega⟩
        reader.firstFailureDuring? ok w ==
          (List.range' start (length+1)).find? fun t => !ok (activeAt true plan t)

#guard compare rows
#guard compare rows.reverse

example (ok : List Nat → Bool) (w : Window) :
    idx.firstFailureDuring? ok w = firstFailureDuring? true rows ok w :=
  auditIndex_firstFailureDuring true rows ok w
