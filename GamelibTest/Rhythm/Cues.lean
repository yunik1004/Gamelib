import Gamelib.Interaction.Rhythm.Cues

namespace GamelibTest.Rhythm.Cues
open Gamelib

private def song : Tempo := { bpm := 137, ticksPerMinute := 60000 }
private def observe : Interval Rat := ⟨3,5,by decide⟩
private def hit : Interval Rat := ⟨15/4,17/4,by grind⟩
private def cue := song.prompt? true observe hit

#guard cue.map (fun p => (p.start,p.target.first,p.target.last,p.stop)) ==
  some (1314,1643,1861,2189)
#guard (song.prompt? true hit observe).isNone
#guard (song.prompt? true observe ⟨4,4,by decide⟩).isNone

private def score (t : Nat) :=
  (Prompt.judge cue.toList [⟨t,⟨true,true⟩⟩] 2200).results

#guard score 1313 == [(.missed,none)]
#guard score 1314 == [(.early,some 0)]
#guard score 1642 == [(.early,some 0)]
#guard score 1643 == [(.hit,some 0)]
#guard score 1861 == [(.hit,some 0)]
#guard score 1862 == [(.late,some 0)]
#guard score 2189 == [(.late,some 0)]
#guard score 2190 == [(.missed,none)]

private def base : Tempo := { bpm := 120, ticksPerMinute := 60000 }
private def changes : Timeline Rat Rat := [⟨6,240⟩,⟨4,135⟩,⟨4,60⟩]
private def chart := (base.toMap.change 4 60).change 6 240

#guard (chart.prompt? true observe hit).map (fun p =>
  (p.start,p.target.first,p.target.last,p.stop)) == some (1500,1875,2250,3000)

private def checkChart : Bool := Id.run do
  let .ok m := base.toMap.schedule changes | return false
  let some p := m.prompt? true observe hit | return false
  for t in List.range 5001 do
    let pos : Rat := if t ≤ 2000 then (t : Rat)/500
      else if t ≤ 4000 then 4 + ((t : Rat)-2000)/1000
      else 6 + ((t : Rat)-4000)/250
    if m.beatAt t != pos || m.timeAt pos != t then return false
    if decide (p.target.contains t) != decide (hit.contains pos) then return false
  return true

#guard checkChart

private def rows : List (BeatCue Bool) :=
  [.press true observe hit,.rest true (Tempo.around 5 (1/4)),.press false observe hit]

#guard match BeatCue.compile chart rows with
  | .error _ => false
  | .ok cs =>
    let events : Timeline Nat (KeyChange Bool) := [⟨2000,true,true⟩,⟨2250,true,false⟩]
    (InputCue.judge cs events 3500).results == [(.hit,some 0),(.hit,none),(.missed,none)]

#guard match BeatCue.compile song.toMap
    [.rest true (Tempo.around 1 0),.press true observe hit,.press false hit observe] with
  | .error indices => indices == [0,2]
  | .ok _ => false

private def tiny := Tempo.around (1/1000) (1/2000)
private def narrow := Tempo.around (1/1000) 0
private def invalid : List (BeatCue Bool) :=
  [.press true narrow tiny, .rest false (Tempo.around 0 0), .rest true tiny,
   .press true narrow tiny, .press false observe (Tempo.around 3 1),
   .press false observe (Tempo.around 5 1)]

#guard BeatCue.diagnostics chart invalid ==
  [(0,[.hitStartsEarly,.hitEndsLate,.noHitTick]),(2,[.noRestTick]),
   (3,[.hitStartsEarly,.hitEndsLate,.noHitTick]),(4,[.hitStartsEarly]),(5,[.hitEndsLate])]
#guard (BeatCue.diagnostics chart rows).isEmpty
#guard (BeatCue.diagnostics chart (K := Bool) []).isEmpty
#guard BeatCue.issues chart (.rest true (Tempo.around (-1) 0)) == [.noRestTick]
#guard BeatCue.issues chart (.press true tiny tiny) == [.noHitTick]
#guard BeatCue.issues chart (.press true observe observe) == []

-- Enumerate integer ticks independently on a clock with two ticks per beat.
private def slow : Tempo := {bpm := 60,ticksPerMinute := 120}
private def quarterSpan (n : Nat) :=
  Tempo.around ((((n%9 : Nat) : Rat)-2)/4) (((n/9 : Nat) : Rat)/4)

private def compareIssues (n : Nat) :=
  let obs := quarterSpan (n%36)
  let target := quarterSpan (n/36)
  let sampled := (List.range 6).any fun (t : Nat) => target.contains ((t : Rat)/2)
  let bad := BeatCue.issues slow.toMap (.press true obs target)
  let quiet := BeatCue.issues slow.toMap (.rest true target)
  (bad.contains .hitStartsEarly == decide (target.first < obs.first)) &&
    (bad.contains .hitEndsLate == decide (obs.last < target.last)) &&
    (bad.contains .noHitTick == !sampled) && (quiet.contains .noRestTick == !sampled)

#guard (List.range 1296).all compareIssues

end GamelibTest.Rhythm.Cues
