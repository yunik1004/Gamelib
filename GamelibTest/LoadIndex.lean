import Gamelib.Time.LoadIndex

namespace GamelibTest.LoadIndex
open Gamelib

private def tasks : List (Booking Bool Nat) :=
  [⟨true,5,⟨1,4,by decide⟩⟩,⟨false,100,⟨1,6,by decide⟩⟩,⟨true,2,⟨3,8,by decide⟩⟩,
   ⟨true,3,⟨4,9,by decide⟩⟩,⟨true,8,⟨8,10,by decide⟩⟩]

private def c : Capacity Nat := ⟨4,id⟩
private def span (a d : Nat) : Window := ⟨a,a+d+1,by omega⟩
private def windows :=
  (List.range 6).flatMap fun a => (List.range 4).map (span a)

-- Compare two successive additions against explicit sampling. Read the
-- original and intermediate indices again after each update.
private def check (stop : Nat) (w v : Window) :=
  let base := Gamelib.LoadIndex.build c true tasks stop
  let one := base.add w 6
  let two := one.add v 3
  windows.all fun query =>
    let ticks := (List.range stop).filter query.active
    let scan := fun f : Nat → Nat => (ticks.map f).max?.getD 0
    let before := c.loadAt true tasks
    let middle := fun t => before t + if w.active t then 6 else 0
    let final := fun t => middle t + if v.active t then 3 else 0
    let earliest := fun limit =>
      (ticks.find? fun t => limit < final t).map fun t => (t,final t)
    let peak := scan final
    let point := (ticks.find? fun t => final t == peak).map fun t => (t,peak)
    base.peakDuring query == scan before &&
      one.peakDuring query == scan middle &&
      two.peakDuring query == scan final &&
      two.peakTimeDuring? query == point.map Prod.fst &&
      two.peakPointDuring? query == point &&
    [0,4,7,10,16].all fun limit => two.firstExcess query limit == earliest limit

example : ([0,1,3,6,10].all fun stop =>
    windows.all fun w => windows.all (check stop w)) = true := by native_decide

-- Add batches in either owner's calendar and compare with a fresh index.
private def batches (owner : Bool) (stop split : Nat) :=
  let initial := Gamelib.LoadIndex.build c owner (tasks.take split) stop
  let joined := initial.addBookings c owner (tasks.drop split)
  let rebuilt := Gamelib.LoadIndex.build c owner tasks stop
  windows.all fun w =>
    joined.peakPointDuring? w == rebuilt.peakPointDuring? w &&
    joined.firstExcess w 4 == rebuilt.firstExcess w 4 &&
    initial.peakPointDuring? w ==
      (Gamelib.LoadIndex.build c owner (tasks.take split) stop).peakPointDuring? w

#guard [false,true].all fun owner => [0,1,3,6,10].all fun stop =>
  (List.range (tasks.length+1)).all (batches owner stop)
#guard (Gamelib.LoadIndex.empty 0).peakPointDuring? (span 0 0) == none
#guard (Gamelib.LoadIndex.empty 2).peakPointDuring? (span 1 4) == some (1,0)
#guard ((Gamelib.LoadIndex.empty 5).addBookings c true [tasks[0],tasks[0]]).peakPointDuring?
  (span 0 5) == some (1,10)

private def late := (Gamelib.LoadIndex.empty (10^60)).add (span (10^55) 4) 13
private def both := late.add ⟨0,10^60,by decide⟩ 7

#guard both.peakDuring (span (10^55+4) 5) == 20
#guard both.peakDuring (span (10^55+5) 5) == 7
#guard late.peakDuring (span (10^55+5) 5) == 0
#guard both.peakDuring (span (10^60) 1) == 0
#guard (both.add (span 1 1) 0).peakDuring (span 1 1) == 7

#guard both.peakPointDuring? (span 0 (10^60)) == some (10^55,20)
#guard both.peakTimeDuring? (span 0 (10^60)) == some (10^55)
#guard both.peakTimeDuring? (span (10^55+2) 8) == some (10^55+2)
#guard late.peakTimeDuring? (span (10^60-1) 8) == some (10^60-1)
#guard late.peakTimeDuring? (span (10^60) 8) == none

#guard both.firstExcess (span 0 (10^60)) 7 == some (10^55,20)
#guard both.firstExcess (span (10^55+2) 8) 7 == some (10^55+2,20)
#guard both.firstExcess (span 0 (10^55-1)) 7 == none
#guard both.firstExcess (span 0 (10^60)) 20 == none
#guard both.firstExcess (span (10^60) 20) 0 == none

-- A clean index result beyond its horizon says nothing about later bookings.
private def short := Gamelib.LoadIndex.build c true tasks 8
#guard short.peakPointDuring? (span 5 5) == some (5,5)
#guard c.peakPointDuring true tasks (span 5 5) == (8,11)
#guard short.peakPointDuring? (span 8 1) == none
#guard short.firstExcess (span 5 5) 5 == none
#guard c.firstExcess true tasks (span 5 5) 5 == some (8,11)
#guard c.firstExcess true tasks ⟨4,8,by decide⟩ 5 == none
#guard c.firstExcessAfter true tasks 2 4 == some (2,5)
#guard c.firstExcessAfter true tasks 10 0 == none
#guard c.firstOverload? true tasks == some 1
#guard c.firstOverload? true [] == none
#guard c.firstOverload? false tasks == some 1

private def compare (owner : Bool) (start duration limit : Nat) :=
  let w := span start duration
  let index := Gamelib.LoadIndex.build c owner tasks 20
  let sample := c.loadAt owner tasks
  let scan := fun stop =>
    ((List.range stop).find? fun t => start ≤ t && limit < sample t).map fun t => (t,sample t)
  let hit := c.firstExcess owner tasks w limit
  let clipped := Gamelib.LoadIndex.build c owner tasks 8
  hit == scan w.stop && hit == index.firstExcess w limit &&
    clipped.firstExcess w limit == hit.filter (fun row => row.1 < 8) &&
    c.firstExcessAfter owner tasks start limit == scan 20 &&
    ({c with limit}).firstOverload? owner tasks ==
      ((List.range 20).find? fun t => limit < sample t)

example : ([true,false].all fun owner => (List.range 12).all fun start =>
    (List.range 7).all fun duration => [0,4,5,7,8,11,100].all (compare owner start duration)) =
    true := by native_decide

private def distant : List (Booking Bool Nat) :=
  [⟨true,3,span (10^55) 4⟩, ⟨true,3,span (10^55) 4⟩]
#guard c.firstExcess true distant (span 0 (10^60)) 4 == some (10^55,6)
#guard c.firstExcessAfter true distant (10^55+4) 5 == some (10^55+4,6)
#guard c.firstExcessAfter true distant (10^55+5) 5 == none

end GamelibTest.LoadIndex
