import Gamelib.Presentation.Captions
import Gamelib.Time.Runs.Bookings
import Gamelib.Time.Runs.Duration
import Gamelib.Time.Capacity.Overload
import Gamelib.Time.Capacity.Peak.Basic

namespace GamelibTest.Captions
open Gamelib

private def pool : VoicePool Nat := ⟨1,id⟩
private def clips : List (Booking Bool Nat) := [
  ⟨false,5,⟨0,20,by decide⟩⟩, ⟨true,1,⟨2,10,by decide⟩⟩, ⟨true,2,⟨6,8,by decide⟩⟩,
  ⟨true,1,⟨6,8,by decide⟩⟩, ⟨true,1,⟨8,12,by decide⟩⟩]

private def rows : List (Caption String) := [
  ⟨1,"second",⟨4,6,by decide⟩⟩, ⟨1,"first",⟨2,4,by decide⟩⟩, ⟨2,"bell",⟨6,8,by decide⟩⟩, ⟨4,"repeat",⟨8,12,by decide⟩⟩]

private def check (xs : List (Caption String)) (lead linger : Nat := 0) :=
  Caption.audit xs pool true clips (fun _ => true) lead linger

#guard (check rows).ok
#guard (check []).gaps == [(1,2),(2,6),(4,8)]
#guard (check (rows.drop 1)).gaps == [(1,4)]
#guard (Caption.audit (C := String) [] pool true clips (fun v => v.task == 2) 0 0).gaps == [(2,6)]
#guard (Caption.audit rows pool true clips (fun _ => false) 0 0).ok
#guard (Caption.audit rows {pool with limit := 0} true clips (fun _ => true) 10 10).outside.length == 4

private def extra : List (Caption String) := [
  ⟨0,"other bus",⟨1,4,by decide⟩⟩, ⟨1,"interrupted",⟨2,10,by decide⟩⟩, ⟨3,"rejected",⟨6,8,by decide⟩⟩,
  ⟨4,"early",⟨7,10,by decide⟩⟩, ⟨5,"unknown",⟨1,3,by decide⟩⟩]
#guard (check (rows ++ extra)).outside.map (·.booking) == [0,1,3,4,5]
#guard (check (rows ++ extra) 1 4).outside.map (·.booking) == [0,3,5]
#guard (check (rows ++ extra) 0 3).outside.length == 5

#guard Window.coveredUntil [⟨8,12,by decide⟩,⟨1,5,by decide⟩,⟨4,8,by decide⟩,⟨2,3,by decide⟩,⟨1,5,by decide⟩] 2 == 12
#guard Window.coveredUntil [⟨1,3,by decide⟩,⟨4,7,by decide⟩] 3 == 3
#guard Window.coveredUntil [⟨0,1000000000000,by decide⟩] 0 == 1000000000000

-- Compare with a direct scan over every triple of windows on endpoints 0 through 5.
private def windows : List Window := (List.range 5).flatMap fun a =>
  ((List.range 6).filterMap fun b => if h : a < b then some ⟨a,b,h⟩ else none)

private def compareCoverage := windows.all fun x => windows.all fun y => windows.all fun z =>
  (List.range 6).all fun start =>
    let ws := [x,y,z]
    let expected := (List.range 6).find? fun t => start ≤ t && !(ws.any fun w => w.active t)
    some (Window.coveredUntil ws start) == expected

#guard windows.length == 15
#guard compareCoverage

-- Missing rows follow booking order. Extra rows follow reverse caption order.
private def longScene :=
  let ws := (List.range 4096).map fun i => (⟨i,i+1,by omega⟩ : Window)
  let bs : List (Booking Unit Nat) := ws.map fun w => ⟨(),0,w⟩
  let cs : List (Caption Unit) := ws.reverse.map fun w =>
    ⟨if w.start % 1024 == 0 then w.start + 4096 else w.start,(),w⟩
  Caption.audit cs pool () bs (fun _ => true) 0 0

#guard longScene.gaps == [(0,0),(1024,1024),(2048,2048),(3072,3072)]
#guard longScene.outside.map (·.booking) == [7168,6144,5120,4096]

private def details (cs : List (Caption String)) (i lead linger : Nat) :=
  Caption.timingRuns cs (pool.durations true clips) (·.slot.start) (fun _ => true)
    lead linger i (Window.mk 0 15)

private def bounds (ws : List Window) := ws.map fun w => (w.start,w.stop)

#guard bounds (details extra 1 0 1).outside == [(7,10)]
#guard bounds (details extra 3 10 10).outside == [(6,8)]
#guard bounds (details extra 0 10 10).outside == [(1,4)]
#guard bounds (details extra 5 10 10).outside == [(1,3)]
#guard bounds (details [] 1 10 10).missing == [(2,6)]
#guard bounds (details rows 1 0 0).outside == []

private def ticks (ws : List Window) := ws.flatMap fun s => List.range' s.start (s.stop-s.start)

-- Check both diagnostics against actual playback with a tick-by-tick tolerance search.
private def compareTiming (x y : Window) (i lead linger : Nat) (needed : Bool) :=
  let cs : List (Caption Unit) := [⟨i,(),x⟩,⟨i,(),y⟩,⟨i+1,(),Window.mk 0 15⟩]
  let r := Caption.timingRuns cs (pool.durations true clips) (·.slot.start)
    (fun _ => needed) lead linger i (Window.mk 1 7)
  let playing := (List.range 12).filter fun t =>
    (pool.playingAt true clips t).any (·.index == i)
  let shown := fun t => x.active t || y.active t
  let review := List.range' 1 6
  ticks r.missing == review.filter (fun t => needed && playing.contains t && !shown t) &&
    ticks r.outside == review.filter (fun t =>
      shown t && !(playing.any fun u => u ≤ t+lead && t ≤ u+linger))

#guard windows.all fun x => windows.all fun y =>
  [1,2,3].all fun i => [0,2].all fun lead => [0,1].all fun linger =>
    [false,true].all (compareTiming x y i lead linger)

private def batchCheck (mask limit : Nat) :=
  let cs := (rows ++ extra).zipIdx.filterMap fun (c,i) => if mask.testBit i then some c else none
  let mixer := {pool with limit}
  let ds := mixer.durations true clips
  let reports := Caption.timingByBooking cs ds (·.slot.start) (fun _ => true) 1 1 (Window.mk 1 11)
  let combined := Caption.TimingRuns.merge reports
  let playing := fun t => mixer.playingAt true clips t
  let missing := fun t => (playing t).any fun v =>
    !(cs.any fun c => c.booking == v.index && c.slot.active t)
  let outside := fun t => cs.any fun c => c.slot.active t &&
    !([t-1,t,t+1].any fun u => (playing u).any (·.index == c.booking))
  let review := List.range' 1 10
  ticks combined.missing == review.filter missing &&
    ticks combined.outside == review.filter outside

#guard (List.range 512).all fun mask => (List.range 3).all (batchCheck mask)

private def repeated : List (VoicePool.Voice Nat × Nat) :=
  [(⟨8,0,Window.mk 4 9⟩,5),(⟨2,0,Window.mk 2 6⟩,4),(⟨8,0,Window.mk 3 6⟩,3)]

private def reports := Caption.timingByBooking
  [⟨7,(),Window.mk 4 5⟩,⟨1,(),Window.mk 5 7⟩,⟨7,(),Window.mk 4 5⟩]
  repeated (·.slot.start) (fun _ => true) 0 0 (Window.mk 0 10)

#guard reports.map Prod.fst == [8,2,7,1]
#guard (reports.map fun p => Window.totalTicks p.2.missing).sum == 10
#guard bounds (Caption.TimingRuns.merge reports).missing == [(2,9)]
#guard bounds (Caption.TimingRuns.merge reports).outside == [(4,7)]
#guard (Caption.TimingRuns.merge []).missing.isEmpty

private def largeBatch :=
  let ds : List (VoicePool.Voice Unit × Nat) := (List.range 4096).map fun i =>
    (⟨i,(),⟨i,i+1,by omega⟩⟩,1)
  let cs := ds.reverse.map fun (v,_) => (⟨v.index,(),v.slot⟩ : Caption Unit)
  Caption.timingByBooking cs ds (·.slot.start) (fun _ => true) 0 0 (Window.mk 0 4096)

#guard largeBatch.length == 4096 && largeBatch.all fun (_,r) =>
  r.missing.isEmpty && r.outside.isEmpty

private def missingPlan := Window.bookingsBy () reports Prod.fst (·.2.missing)
private def budget : Capacity Nat := {limit := 1}
#guard budget.peak () missingPlan == 2
#guard budget.peakTime () missingPlan == 3
#guard (budget.overloadWindows () missingPlan).map (fun (w,ids) => (w.start,w.stop,ids)) ==
  [(3,6,[8,2])]

end GamelibTest.Captions
