import Gamelib.Time.Routing.Indexed

namespace GamelibTest.RoutingIndexed
open Gamelib

#guard_msgs (drop info) in
#check_failure Gamelib.Assignment.solve

private structure Key where
  id : Nat
  deriving DecidableEq

-- A hash collision must never merge distinct keys.
private instance : Hashable Key where
  hash _ := 0

private abbrev Item := Booking Unit Nat
private def atTick (i : Nat) : Item := ⟨(),i,⟨i,i+1,by omega⟩⟩
private def options (_ : Item) := [false,true]
private def tracks := (List.range 6).map atTick
private def key (b : Item) : Key := ⟨b.task % 2⟩

#guard (Booking.auditStableIndexed options key tracks
  [false,true,true,false,false,false]).moved == [(0,2),(1,3),(1,5),(2,4)]
#guard (Booking.auditStableIndexed options key tracks [false,true,true]).moved == [(0,2)]
#guard (Booking.auditStableIndexed options key [] [true]).supplied == 1
#guard (Booking.auditStableIndexed options key [] []).ok

private def compareReports (mask bits len : Nat) :=
  let group := fun b : Item => Key.mk (mask.testBit b.task).toNat
  let slots := (List.range len).map bits.testBit
  let allowed := fun b : Item => [b.task % 2 == 0]
  let items := [atTick 1,atTick 0,atTick 1,atTick 2,atTick 3]
  let report := Booking.auditStableIndexed allowed group items slots
  report == Booking.auditStable allowed group items slots &&
    Booking.checkStableIndexed allowed group items slots == report.ok

#guard (List.range 16).all fun mask => (List.range 64).all fun bits =>
  (List.range 7).all (compareReports mask bits)

private def large (n : Nat) :=
  let xs := (List.range n).map atTick
  let slots := List.replicate n false
  let shared := fun _ : Item => 0
  Booking.checkStableIndexed options Booking.task xs slots &&
    Booking.checkStableIndexed options shared xs slots &&
    !Booking.checkStableIndexed options shared xs ((List.range n).map (·.testBit 0)) &&
    (Booking.auditStableIndexed options Booking.task xs slots).ok &&
    (Booking.auditStableIndexed options shared xs slots).ok &&
    (Booking.auditStableIndexed options shared (xs ++ [atTick n]) (slots ++ [true])).moved.length == n

-- Alternating slots under a single key would produce 625 million moved pairs.
#guard large 50000

#guard Booking.checkStableIndexed options key [] []
#guard !Booking.checkStableIndexed options key tracks [true]
#guard !Booking.checkStableIndexed options key [] [true]
#guard !Booking.checkStableIndexed options key tracks [false,true,false,true,false,false]
#guard Booking.checkStableIndexed options key tracks [false,true,false,true,false,true]

#guard consistentBy Prod.fst Prod.snd [(0,true),(1,false),(0,true)]
#guard !consistentBy Prod.fst Prod.snd [(0,true),(1,false),(0,false)]

end GamelibTest.RoutingIndexed
