import Gamelib.Presentation.LiveTimer

open Gamelib
namespace LiveTimerTest

def timer : TimerFormat := { ticksPerSecond := 2, places := 1 }
def cues : List (TimerFormat.Cue String) :=
  [⟨0,"end"⟩,⟨14,"ring"⟩,⟨20,"ready"⟩,⟨10,"flash"⟩,⟨10,"flash"⟩]

def init := timer.beginLive 7 4 cues
def hold := init.1.advance (10^12) true
def next := hold.1.advance 3 false
#guard timer.liveAt 7 4 cues (PausePlan.prepare []).index 1 == init.1
#guard init.2 == [⟨7,"ready"⟩]
#guard init.1.advance 0 false == (init.1,[])
#guard hold.1.active == 0 && hold.2.isEmpty
#guard next.2 == [⟨10^12+9,"ring"⟩,⟨10^12+9,"flash"⟩,⟨10^12+9,"flash"⟩]
#guard (next.1.advance 10 false).2 == [⟨10^12+11,"end"⟩]
#guard ((next.1.advance 10 false).1.advance 10 false).2 == []
#guard (timer.beginLive 7 0 cues).2 == cues.map fun c => ⟨7,c.event⟩

def compare (mask start duration : Nat) : Bool := Id.run do
  let plan := PausePlan.prepare (((List.range 8).filter mask.testBit).map
    fun t => ⟨t,t+1,by omega⟩)
  let idx := plan.index
  let schedule := timer.scheduleCues idx start duration cues
  let (initial,first) := timer.beginLive start duration cues
  let mut live := initial
  let mut seen := first
  for t in List.range' start (8-start) do
    let (state,batch) := live.advance 1 (mask.testBit t)
    if state != timer.liveAt start duration cues idx (t+1) then return false
    seen := seen ++ batch
    live := state
  let (final,last) := live.advance duration false
  return seen ++ last == schedule && final.pending.isEmpty

#guard (List.range 256).all fun mask =>
  [0,3,7].all fun start => [0,2,4,5,8].all (compare mask start)

end LiveTimerTest
