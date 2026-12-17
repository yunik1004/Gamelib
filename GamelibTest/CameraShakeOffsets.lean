import Gamelib.Space.CameraShake.Offsets

open Gamelib Gamelib.CameraShake

private def burst := play 0 10 [(0,(99,0)),(3,(3,-4)),(2,(-2,1))]
#guard offset 0 burst 9 == (0,0)
#guard offset 0 burst 10 == (3,-4)
#guard offset 0 burst 13 == (-2,1)
#guard offset 0 burst 15 == (0,0)
#guard firstExcess? 0 burst 5 == none
#guard firstExcess? 0 burst 4 == some 10
#guard (firstExcess? 0 burst 4).any (· ≤ 10)
#guard !(firstExcess? 0 burst 4).any (· < 10)
#guard !(firstExcess? 0 burst 5).any (· ≤ 100)
example (r stop : Nat) :
    (firstExcess? 0 burst r).any (· < stop) ↔
      ∃ t < stop, r ^ 2 < squared (offset 0 burst t) :=
  (firstExcess_first 0 burst r).before stop

#guard project 0 burst true true 10 (1,1) == (4,-3)
#guard project 0 burst false true 10 (1,1) == (1,1)
#guard project 0 burst true false 10 (1,1) == (1,1)
#guard peakTick 1 burst == 0

private def delayed := play 0 0 [(10^12,(-2,0))] ++ play 0 0 [(10^12+1,(3,0))]
#guard firstExcess? 0 delayed 1 == some (10^12)
#guard peakTick 0 delayed == 10^12
#guard Capacity.firstFailure? 0 delayed (fun xs => !xs.isEmpty) == some (10^12+1)
#guard Capacity.firstFailure? 0 burst (fun xs => !xs.isEmpty) == some 0

private def small := (List.range 4).all fun start =>
  (List.range 5).all fun hold =>
    (List.range 6).all fun radius =>
      let plan := play 1 0 [(8,(9,9))] ++ play 0 start [(hold,(2,-1))] ++
        play 0 1 [(2,(-2,1)),(3,(1,-3))]
      firstExcess? 0 plan radius ==
        (List.range 9).find? fun t => radius^2 < squared (offset 0 plan t)
#guard small

-- Long runs include both skipped and positive holds.
private def long := play 0 7 (List.replicate 100000 (0,(8,9)) ++
  List.replicate 100000 (1,(-2,3)))
#guard long.length == 100000
#guard long.head?.map (·.slot.start) == some 7
#guard long.getLast?.map (·.slot.stop) == some 100007
#guard mix (long.map Booking.task) == (-200000,300000)

example (left right : List (Booking Nat Motion.Point)) (t : Nat)
    (a : offset 0 left t = (5,-3)) (b : offset 0 right t = (-5,3)) :
    offset 0 (left ++ right) t = (0,0) := by
  rw [offset_append,a,b]
  rfl
