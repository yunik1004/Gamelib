import Gamelib.Time.UnitPlayback

namespace GamelibTest.UnitPlayback
open Gamelib Gamelib.UnitClock

def movie : UnitClock Frame := {rate := ⟨24⟩,origin := ⟨1/8⟩}
def game : UnitClock Tick := {rate := ⟨60⟩}
def keys : Timeline (Quantity Frame) String :=
  [⟨⟨1⟩,"start"⟩,⟨⟨3⟩,"pan"⟩,⟨⟨3⟩,"end"⟩]
#guard movie.timeline? game keys == some [⟨⟨10⟩,"start"⟩,⟨⟨15⟩,"pan"⟩,⟨⟨15⟩,"end"⟩]
#guard movie.timeline? game keys.reverse ==
  some [⟨⟨15⟩,"end"⟩,⟨⟨15⟩,"pan"⟩,⟨⟨10⟩,"start"⟩]
#guard movie.timeline? game (keys ++ [⟨⟨4⟩,"bad"⟩]) == none
#guard movie.playback? game ⟨3⟩ keys == some (15,[⟨10,"start"⟩,⟨15,"pan"⟩,⟨15,"end"⟩])
#guard movie.playback? game ⟨3⟩ keys.reverse == none
#guard movie.playback? game ⟨1⟩ keys == none
#guard movie.playback? game ⟨4⟩ keys == none
#guard movie.playback? game ⟨1⟩ ([] : Timeline (Quantity Frame) String) == some (10,[])

#guard movie.timelineIssue? game keys == none
#guard movie.timelineIssue? game (keys ++ [⟨⟨4⟩,"bad"⟩,⟨⟨6⟩,"later"⟩]) ==
  some ⟨3,⟨4⟩,⟨35/2⟩⟩
#guard game.timelineIssue? movie [⟨⟨0⟩,"early"⟩] == some ⟨0,⟨0⟩,⟨-3⟩⟩
example : True := by
  fail_if_success have _wrong := movie.convert? game (⟨1⟩ : Quantity Tick)
  trivial

inductive Meter
def v : Velocity3 Meter Second := ⟨⟨3⟩,⟨-1⟩,⟨1/2⟩⟩
#guard (v.perSample game).displacement ⟨30⟩ == ⟨⟨3/2,-1/2,1/4⟩⟩
#guard (v.perSample movie).displacement ⟨12⟩ == v.displacement (seconds ⟨500⟩)
#guard (v.perSample movie).displacement ⟨0⟩ == ⟨⟨0,0,0⟩⟩

end GamelibTest.UnitPlayback
