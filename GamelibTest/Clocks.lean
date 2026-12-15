import Gamelib.Time.Clock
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
