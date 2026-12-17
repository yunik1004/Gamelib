import Gamelib.Presentation.Markers.Seek

namespace GamelibTest.MarkerSeek
open Gamelib Gamelib.Animation

private def idle : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩]⟩
private def source : Timeline Nat Nat := [⟨2,7⟩,⟨0,4⟩,⟨2,3⟩,⟨2,7⟩,⟨3,5⟩]

-- Build the expected timeline by sampling every tick, including empty and
-- reversed queries, then seek every valid index and the first missing one.
private def compare (duration : Nat) (looping : Bool) (cut : Option Nat) : Bool := Id.run do
  let some clip := idle.prepare duration | return false
  let raw := source.filter (·.atTime < duration)
  let .ok markers := clip.markers raw | return false
  let l : Layer Unit := {
    clip, slot := ⟨2,10,by decide⟩, mode := .override, looping, cut
    weight := 0, mask := fun _ => false }
  return (List.range 12).all fun start => (List.range 12).all fun stop =>
    let expected := (List.range' start (stop-start)).flatMap fun t =>
      raw.filterMap fun m =>
        if (l.localTick t).map Fin.val == some m.atTime then some (Timed.mk t m.event) else none
    (List.range (expected.length+1)).all fun i =>
      l.eventAt? markers start stop i == expected[i]? &&
        [0,1,3,20].all fun limit =>
          l.eventSlice markers start stop i limit == ((expected.drop i).take limit)

#guard [1,2,3,4].all fun d => [true,false].all fun looping =>
  [none,some 0,some 4,some 7,some 10].all (compare d looping)

-- The final cycle has three declarations at local tick two. The cut lands
-- on the last marker, so the third tied event is the final emission.
#guard Id.run do
  let some clip := idle.prepare 4 | return false
  let .ok markers := clip.markers source | return false
  let rounds := 10^40
  let finish := 1 + 4*rounds
  let l : Layer Unit := {
    clip, slot := ⟨1,10^50,by decide⟩, mode := .additive, looping := true
    cut := some (finish-1) }
  let seek := l.eventAt? markers 0 (10^50)
  let slice := l.eventSlice markers 0 (10^50)
  let cycles := 10^30
  let t := 1 + 4*cycles
  return seek 0 == some ⟨1,4⟩ &&
    seek (5*rounds-4) == some ⟨finish-2,7⟩ &&
    seek (5*rounds-3) == some ⟨finish-2,3⟩ &&
    seek (5*rounds-2) == some ⟨finish-2,7⟩ &&
    seek (5*rounds-1) == none &&
    slice (5*cycles+2) 2 == [⟨t+2,3⟩,⟨t+2,7⟩] &&
    slice (5*cycles+3) 4 == [⟨t+2,7⟩,⟨t+3,5⟩,⟨t+4,4⟩,⟨t+6,7⟩] &&
    slice (5*rounds-3) (10^60) == [⟨finish-2,3⟩,⟨finish-2,7⟩] &&
    slice (10^60) 1 == [] &&
    slice 0 0 == [] &&
    l.eventAt? markers (finish-2) finish 1 == some ⟨finish-2,3⟩ &&
    (l.eventAt? ([] : Timeline (Fin clip.duration) Nat) 0 finish 0).isNone

-- Skip every even declaration and seek the last of 50,000 tied events.
#guard Id.run do
  let some clip := idle.prepare 2 | return false
  let raw := (List.range 100000).map fun i => Timed.mk (i%2) i
  let .ok markers := clip.markers raw | return false
  let l : Layer Unit := { clip, slot := ⟨0,2,by decide⟩, mode := .override }
  return l.eventAt? markers 1 2 49999 == some ⟨1,99999⟩

end GamelibTest.MarkerSeek
