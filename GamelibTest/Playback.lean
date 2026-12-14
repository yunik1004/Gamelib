import Gamelib.Time.Playback

open Gamelib
namespace PlaybackTest

abbrev Clip := Booking Bool (String × Int)
def value (b : Clip) := b.task.2
def names (xs : List Clip) := (Booking.schedule value true xs).entries.map (·.task.1)

def queue : List Clip := [
  ⟨true,("exit",5),⟨4,8,by decide⟩⟩,
  ⟨true,("intro",4),⟨0,4,by decide⟩⟩,
  ⟨true,("recap",8),⟨0,8,by decide⟩⟩,
  ⟨false,("music",100),⟨0,9,by decide⟩⟩,
  ⟨true,("noise",-3),⟨8,9,by decide⟩⟩]

#guard names queue == ["intro","exit"]
#guard (Booking.schedule value true queue).score == 9
#guard (Booking.schedule value false queue).score == 100
#guard names [] == []
#guard names [⟨true,("silence",0),⟨0,10,by decide⟩⟩] == []
#guard names [⟨true,("first",7),⟨0,3,by decide⟩⟩,
  ⟨true,("last",7),⟨0,4,by decide⟩⟩] == ["last"]
#guard names [⟨true,("long",12),⟨1,1000000000,by decide⟩⟩,
  ⟨true,("short",5),⟨12,13,by decide⟩⟩] == ["long"]
#guard names (queue ++ queue) == ["intro","exit"]

example (t : Nat) :
    (Capacity.activeAt true (Booking.schedule value true queue).entries t).length ≤ 1 :=
  Booking.schedule_single value true queue t

-- Compare with a tick-by-tick occupancy check on every subset.
private def subsets : List Clip → List (List Clip)
  | [] => [[]]
  | x :: xs =>
    let rest := subsets xs
    rest ++ rest.map (x :: ·)

private def fits (xs : List Clip) : Bool :=
  xs.all (·.owner) && (List.range 4).all fun t =>
    (xs.countP fun b => b.slot.start ≤ t && t < b.slot.stop) ≤ 1

private def check (xs : List Clip) : Bool :=
  let result := Booking.schedule value true xs
  let scores := ((subsets xs).filter fits).map fun ys => (ys.map value).sum
  result.score == scores.foldl max 0 && result.score == (result.entries.map value).sum &&
    fits result.entries

private def samples : Nat → List (List Clip)
  | 0 => [[]]
  | n+1 =>
    let rest := samples n
    let choices : List Clip := [
      ⟨true,("a",3),⟨0,2,by decide⟩⟩, ⟨true,("b",5),⟨1,3,by decide⟩⟩,
      ⟨true,("c",3),⟨2,4,by decide⟩⟩, ⟨true,("d",4),⟨0,4,by decide⟩⟩,
      ⟨true,("e",-2),⟨3,4,by decide⟩⟩, ⟨false,("f",8),⟨0,1,by decide⟩⟩]
    choices.flatMap fun b => rest.map (b :: ·)

#guard (samples 4).all check
end PlaybackTest
