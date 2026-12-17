import Gamelib.Time.Routing.Audit

namespace GamelibTest.RoutingAudit
open Gamelib

#guard_msgs (drop info) in
#check_failure Gamelib.Assignment.solve
#guard_msgs (drop info) in
#check_failure Gamelib.TimedLayout

private def cards : List (Booking Unit Nat) :=
  [⟨(),0,Window.mk 0 2⟩,⟨(),1,Window.mk 2 4⟩,⟨(),2,Window.mk 1 3⟩]

-- The rule is directed. The earlier input must have the smaller value on overlap.
private def accepts (a b : Booking Unit Nat × Nat) :=
  !a.1.slot.overlap b.1.slot || a.2 < b.2

private theorem apart (a b : Booking Unit Nat × Nat)
    (h : a.1.slot.stop ≤ b.1.slot.start) : accepts a b := by
  simp [accepts,Window.overlap,Nat.not_lt.mpr h]

#guard BookingScan.conflicts accepts (cards.zip [2,3,1]) apart == [(0,2),(1,2)]
#guard BookingScan.conflicts accepts (cards.zip [0,3,1]) apart == [(1,2)]
#guard BookingScan.separated accepts (cards.zip [1,0,2]) apart
#guard !BookingScan.separated accepts (cards.zip [0,0,0]) apart
#guard BookingScan.separated accepts [] apart

private def both (_ : Booking Unit Nat) := [false,true]
private def shared (_ : Booking Unit Nat) := ()

#guard Booking.checkRouting both [] []
#guard !Booking.checkRouting both cards []
#guard !Booking.checkRouting (fun _ => [false]) cards [false,false,true]
#guard !Booking.checkRouting both cards [false,false,false]
#guard Booking.checkRouting both cards [false,false,true]
#guard !Booking.checkStable both shared cards [false,false,true]
#guard Booking.checkStable both Booking.task cards [false,false,true]
#guard !Booking.checkRouting both (List.replicate 50000 cards[0]) (List.replicate 50000 false)

-- The first assignment fails eligibility after pairing a long proposal.
#guard !Booking.checkRouting (fun _ => [true]) (List.replicate 100000 cards[0])
  (List.replicate 100000 false)

end GamelibTest.RoutingAudit
