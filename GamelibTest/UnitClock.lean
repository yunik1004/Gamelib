import Gamelib.Time.UnitClock

open Gamelib Gamelib.UnitClock
namespace UnitClockTest

def film : UnitClock Frame := {rate := ⟨24⟩, origin := seconds ⟨125⟩}
def logic : UnitClock Tick := {rate := ⟨60⟩}
def audio : UnitClock Tick := {rate := ⟨48000⟩}
def video : UnitClock Frame := {rate := ⟨30000/1001⟩}

#guard seconds ⟨1/2⟩ == ⟨1/2000⟩
#guard milliseconds ⟨-1/8⟩ == ⟨-125⟩
#guard film.position? ⟨1/10⟩ == none
#guard film.position? ⟨1/8⟩ == some ⟨0⟩
#guard film.convert? logic ⟨0⟩ == none
#guard film.convert? logic ⟨1⟩ == some ⟨10⟩
#guard logic.convert? film ⟨10⟩ == some ⟨1⟩
#guard video.convert? audio ⟨1⟩ == none
#guard video.convert? audio ⟨5⟩ == some ⟨8008⟩
#guard video.convert? audio ⟨5*10^30⟩ == some ⟨8008*10^30⟩

inductive Meter
def speed : Rate Meter Second := ⟨6⟩
#guard film.distance speed ⟨12⟩ == ⟨3⟩
#guard film.distance speed ⟨0⟩ == ⟨0⟩
#guard speed.apply (seconds ⟨125⟩) == ⟨3/4⟩

def click : Cue Nat String String := ⟨42,"fx","click"⟩
#guard video.cue? audio ⟨⟨1⟩,click⟩ == none
#guard video.cue? audio ⟨⟨5⟩,click⟩ == some ⟨8008,click⟩
#guard logic.cue? {audio with origin := ⟨1⟩} ⟨⟨59⟩,click⟩ == none

end UnitClockTest
