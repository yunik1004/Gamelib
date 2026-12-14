import Gamelib.Time.Clock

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

end GamelibTest.Clocks
