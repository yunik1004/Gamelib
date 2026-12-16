import Gamelib.Presentation.Timer

open Gamelib
namespace TimerTest

def tenths : TimerFormat := { ticksPerSecond := 60, places := 1, layout := .minutes }
def clock : TimerFormat := { ticksPerSecond := 1000, layout := .hours }
def short : TimerFormat := { ticksPerSecond := 3, places := 2, decimalMark := "," }

#guard tenths.render (tenths.remaining 3600 5) == "1:00.0"
#guard tenths.render (tenths.remaining 3600 6) == "0:59.9"
#guard tenths.render (tenths.remaining 3600 3599) == "0:00.1"
#guard tenths.render (tenths.remaining 3600 3601) == "0:00.0"
#guard tenths.render (tenths.elapsed 3599) == "0:59.9"
#guard tenths.render (tenths.elapsed (61*3600)) == "61:00.0"
#guard clock.render (clock.elapsed 3599999) == "0:59:59"
#guard clock.render (clock.remaining 3599999 0) == "1:00:00"
#guard clock.render (clock.elapsed (100*3600000)) == "100:00:00"
#guard short.render (short.elapsed 1) == "0,33"
#guard short.render (short.remaining 1 0) == "0,34"
#guard short.nextChange (PausePlan.prepare []).index 2 0 == some 1

def pauses := PausePlan.prepare [⟨2,12,by decide⟩,⟨5,15,by decide⟩]
#guard tenths.nextChange pauses.index 60 0 == some 19
#guard tenths.nextChange pauses.index 60 14 == some 19
#guard tenths.nextChange pauses.index 60 19 == some 25
#guard tenths.nextChange pauses.index 60 72 == some 73
#guard tenths.nextChange pauses.index 60 73 == none
#guard tenths.nextChange (PausePlan.prepare [⟨0,10^12,by decide⟩]).index 60 0 ==
  some (10^12 + 6)

-- Count unpaused ticks directly and scan for the first differing display.
def check (fmt : TimerFormat) (plan : PausePlan) (deadline wall : Nat) :=
  let sample := fun t =>
    let active := ((List.range t).filter fun k => !(plan.paused k)).length
    let seconds : Rat := ((deadline - active : Nat) : Rat) / fmt.ticksPerSecond
    (seconds * (10 ^ fmt.places : Nat)).ceil.toNat
  let now := sample wall
  fmt.countdown plan.index deadline wall == now &&
    fmt.nextChange plan.index deadline wall ==
      ((List.range 48).find? fun t => wall < t && sample t != now)

#guard [tenths,clock,short,{ short with places := 0 }].all fun fmt =>
  [PausePlan.prepare [],pauses,PausePlan.prepare [⟨0,4,by decide⟩,⟨8,10,by decide⟩]].all fun plan =>
    [0,1,3,6,12,25].all fun deadline => (List.range 40).all (check fmt plan deadline)

end TimerTest
