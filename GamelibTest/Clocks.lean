import Gamelib.Time.Clock
import Gamelib.Time.CycleIndices
import Gamelib.Time.PausePlan

namespace GamelibTest.Clocks
open Gamelib

inductive Domain where
  | play | music | menu
  deriving DecidableEq

private def active : Gamelib.Clocks Domain := fun _ => ⟨175,false⟩
private def paused := (active.setPaused (· != .menu) true).advance 50
private def resumed := (paused.setPaused (fun _ => true) false).advance 1
private def fade : Ramp := { start := 1, finish := 0, duration := 50 }

#guard (Cursor.mk 174 false).sample fade 175 == 1
#guard (Cursor.mk 200 false).sample fade 175 == 1/2
#guard (Cursor.mk 226 false).sample fade 175 == 0

#guard (paused .play).ticks == 175
#guard ((paused .music).phase 100).val == 75
#guard (paused .menu).sample fade 175 == 0
#guard (paused .music).sample fade 175 == 1
#guard (resumed .music).ticks == 176 && (resumed .menu).ticks == 226
#guard ((resumed .music).advance 24 |>.phase 100).val == 0
#guard ((active .menu).advance 25).sample fade 175 == 1/2

private def window (start len : Nat) : Window := ⟨start,start+len+1,by omega⟩

private def checkPlan (ws : List Window) : Bool := Id.run do
  let p := PausePlan.prepare ws
  let idx := p.index
  let mut ticks := 0
  for t in List.range 24 do
    if p.elapsed t != ticks then return false
    if idx.elapsed t != ticks || idx.paused t != ws.any (·.active t) then return false
    if !(ws.any (·.active t)) then
      ticks := ticks+1
      if p.due ticks != t+1 || idx.due ticks != t+1 then return false
  return p.due 0 == 0 && idx.due 0 == 0

#guard checkPlan []
#guard (List.range 4096).all fun i =>
  checkPlan [window (i%8) (i/8%4), window (i/32%8) (i/256%4), window (i/1024) 2]

private def stop := PausePlan.prepare [⟨4,6,by decide⟩,⟨1,4,by decide⟩,⟨2,5,by decide⟩,⟨1,4,by decide⟩]
private def slow : PlaybackRate := .mk 1 2
private def play := stop.apply (slow.clock.change 2 (.mk 3 2))

#guard (List.range 10).map stop.elapsed == [0,1,1,1,1,1,1,2,3,4]
#guard (List.range 9).map stop.index.nextFree == [0,6,6,6,6,6,6,7,8]
#guard play.position 6 == 1/2
#guard play.position 7 == 1
#guard play.position 8 == 5/2
#guard (List.range 5).map play.due == [0,7,8,9,9]
#guard (PausePlan.prepare [⟨0,10^12,by decide⟩]).due 1 == 10^12+1

private def pulse : Cycle := ⟨0,2,by decide⟩
private def switched := slow.clock.change 2 (.mk 4 1)
private def markers := pulse.toEventGrid.through (stop.index.apply switched).toEventGrid

#guard (List.range 5).map markers.due == [0,8,8,9,9]
#guard markers.nextIndex? 0 0 == none
#guard markers.nextIndex? 5 0 == some 0
#guard markers.nextIndex? 5 6 == some 1
#guard markers.nextIndex? 5 8 == some 1
#guard markers.nextIndex? 5 9 == some 3
#guard markers.nextIndex? 5 10 == none
#guard markers.clipIndices 5 1 7 == []
#guard markers.clipIndices 5 8 9 == [1,2]
#guard markers.clipIndices 4 9 10 == [3]
#guard markers.clipIndices 5 0 (10^30) == [0,1,2,3,4]
#guard markers.clipIndices 5 (10^30) (10^30+1) == []
#guard slow.toEventGrid.clipIndices 3 0 4 == [0,1]

-- Compare every window, including empty and reversed bounds, with a direct scan.
private def checkClip (size : Nat) : Bool :=
  let due := (List.range size).map fun i => (stop.apply switched).due (pulse.due i)
  (List.range 12).all fun start =>
    markers.nextIndex? size start == (due.zipIdx.find? (·.1 ≥ start)).map Prod.snd &&
    (List.range 12).all fun finish =>
      markers.clipIndices size start finish ==
        (due.zipIdx.filter fun e => start ≤ e.1 && e.1 < finish).map Prod.snd

#guard (List.range 8).all checkClip

private def longPlan := PausePlan.prepare ((List.range 50000).map fun i => window (2*i) 0)
#guard longPlan.elapsed 100000 == 50000 && longPlan.due 50000 == 100000

private def cached := longPlan.index
#guard (List.range 10001).all fun i =>
  let t := (7919*i) % 100001
  cached.elapsed t == t/2 && cached.due (t/2) == 2*(t/2) &&
    cached.nextFree t == min 100000 (2*(t/2)+1)
#guard cached.elapsed 100021 == 50021 && cached.due 50021 == 100021
#guard (stop.index.apply (slow.clock.change 2 (.mk 3 2))).position 8 == 5/2

end GamelibTest.Clocks
