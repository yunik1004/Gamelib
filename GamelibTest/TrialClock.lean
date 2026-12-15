import Gamelib.Time.TrialClock

open Gamelib TimeTrial
namespace TrialClockTest

def track : TimeTrial Bool := { gates := [true], laps := 2 }
def pauses := PausePlan.prepare [⟨6,9,by decide⟩,⟨1,4,by decide⟩,⟨3,7,by decide⟩,⟨14,18,by decide⟩]
def log : Timeline Nat (Mark Bool) :=
  [⟨1,.gate true⟩,⟨8,.finish⟩,⟨9,.gate true⟩,⟨10,.finish⟩,
   ⟨10,.gate true⟩,⟨14,.finish⟩,⟨18,.finish⟩,⟨3,.gate true⟩]

#guard ((track.beginAt 0).read pauses.index (log.take 2)).toOption.any fun c =>
  c.wall == 8 && c.state.elapsed == 1 && c.state.next == some (.gate true)
#guard ((track.beginAt 0).read pauses.index log).toOption.any fun c =>
  c.wall == 18 && c.state.elapsed == 6 && c.state.lapTimes == [2,4] &&
    (c.result {}).map Result.total == some 6
#guard (track.beginAt 3).read pauses.index log matches .error ⟨3,1⟩
#guard (track.beginAt 0).read pauses.index [⟨7,.finish⟩,⟨5,.gate true⟩] matches .error ⟨7,5⟩
#guard ((track.beginAt 8).read pauses.index (log.drop 2)).toOption.any fun c =>
  c.state.lapTimes == [1,4]
#guard (List.range (log.length+1)).all fun n =>
  let idx := pauses.index
  ((track.beginAt 0).read idx (log.take n)).toOption.any fun c =>
    (c.read idx (log.drop n)).toOption == ((track.beginAt 0).read idx log).toOption

def distant := PausePlan.prepare [⟨12,1000000000012,by decide⟩]
#guard ((track.beginAt 10).read distant.index
  [⟨10,.gate true⟩,⟨11,.finish⟩,⟨1000000000012,.gate true⟩,⟨1000000000012,.finish⟩]).toOption.any
    fun c => c.state.lapTimes == [1,1]

def sprint : TimeTrial Bool := { gates := [true] }

-- Count each unpaused tick and find the first finish after an active gate.
def agrees (mask gates : Nat) : Bool :=
  let onHold := fun i => mask.testBit i
  let ticks := List.range 7
  let windows : List Window := (ticks.filter onHold).map fun i => ⟨i,i+1,by omega⟩
  let events : Timeline Nat (Mark Bool) := ticks.map fun i =>
    ⟨i,if gates.testBit i then .gate true else .finish⟩
  let active := ticks.filter fun i => !onHold i
  let stop := active.find? fun i =>
    !gates.testBit i && active.any fun j => j < i && gates.testBit j
  let elapsed := fun t => (active.filter (· < t)).length
  ((sprint.beginAt 0).read (PausePlan.prepare windows).index events).toOption.any fun c =>
    c.wall == stop.getD 6 && c.state.elapsed == elapsed c.wall &&
      (c.result {}).map Result.total == stop.map elapsed

#guard (List.range 128).all fun mask => (List.range 128).all (agrees mask)

def completed : TrialClock.Snapshot := ⟨18,0,0,[2,4]⟩

def load (saved : TrialClock.Snapshot) := (track.beginAt 0).restore pauses.index log saved

#guard (load completed).toOption.any fun c => c.snapshot == completed
#guard load { completed with wall := 19 } matches .error (.wall 18 19)
#guard load { completed with remaining := 1 } matches .error (.remaining 0 1)
#guard load { completed with current := 1 } matches .error (.current 0 1)
#guard load { completed with laps := [3,3] } matches .error (.lap ⟨0,some 2,some 3⟩)
#guard load { completed with laps := [2] } matches .error (.lap ⟨1,some 4,none⟩)
#guard load { completed with laps := [2,4,0] } matches .error (.lap ⟨2,none,some 0⟩)
#guard (track.beginAt 0).restore pauses.index (log.take 5) ⟨10,0,0,[2]⟩ matches
  .error (.remaining 1 0)
#guard (track.beginAt 0).restore pauses.index [⟨9,.finish⟩,⟨7,.finish⟩] completed matches
  .error (.rewind ⟨9,7⟩)

-- At each cut, compare resumed replay with uninterrupted replay and mutate
-- each saved field independently. The schedule has two overlapping pauses.
def roundTrip (mask : Nat) : Bool :=
  let initial := track.beginAt 0
  let idx := (PausePlan.prepare [⟨2,4,by decide⟩,⟨3,5,by decide⟩]).index
  let events : Timeline Nat (Mark Bool) := (List.range 8).map fun i =>
    ⟨i,if mask.testBit i then .gate true else .finish⟩
  let expected := (initial.read idx events).toOption
  (List.range 9).all fun n =>
    let pre := events.take n
    let loadAt := fun saved => (initial.restore idx pre saved).toOption
    (initial.read idx pre).toOption.any fun c =>
      let saved := c.snapshot
      (loadAt saved).any (fun d => d == c && (d.read idx (events.drop n)).toOption == expected) &&
      (loadAt {saved with wall := saved.wall + 1}).isNone &&
      (loadAt {saved with remaining := saved.remaining + 1}).isNone &&
      (loadAt {saved with current := saved.current + 1}).isNone &&
      (loadAt {saved with laps := saved.laps ++ [0]}).isNone

#guard (List.range 256).all roundTrip

end TrialClockTest
