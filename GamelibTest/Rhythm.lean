import Gamelib.Interaction.Rhythm

namespace GamelibTest.Rhythm
open Gamelib

private def song : Tempo := { bpm := 137, ticksPerMinute := 60000 }
private def observe : Interval Rat := ⟨3,5,by decide⟩
private def hit : Interval Rat := ⟨15/4,17/4,by grind⟩
private def cue := song.prompt? true observe hit

#guard (Tempo.ofBpm? 0 60000).isNone
#guard (Tempo.ofBpm? (-60) 60000).isNone
#guard (Tempo.ofBpm? 120 0).isNone
#guard (Tempo.ofBpm? (241/2) 60000).isSome
#guard (song.window? (Tempo.around 4 (1/4))).map (·.first) == some 1643
#guard song.due 137 == 60000 && song.due 137000 == 60000000
#guard song.due 1 == 438 && song.due 2 == 876
#guard cue.map (fun p => (p.start,p.target.first,p.target.last,p.stop)) ==
  some (1314,1643,1861,2189)
#guard (song.prompt? true hit observe).isNone
#guard (song.window? ⟨1,1,by decide⟩).isNone
#guard (song.prompt? true observe ⟨4,4,by decide⟩).isNone
#guard (song.window? ⟨-2,-1,by decide⟩).isNone
#guard (song.window? ⟨-1,0,by decide⟩).map (fun w => (w.first,w.last)) == some (0,0)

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

private def fractional : Tempo := { bpm := 241/2, ticksPerMinute := 60000, origin := -3/2 }
#guard fractional.due 0 == 0
#guard fractional.due 241 == 119999
#guard fractional.beatAt 119998 < 241 && fractional.beatAt 119999 > 241

private def check (m : Tempo) : Bool := Id.run do
  for t in List.range 2400 do
    let pos := ((t : Rat) - m.origin) * m.bpm / m.ticksPerMinute
    if m.beatAt t != pos then return false
    if ((m.window? hit).any fun w => w.contains t) != decide (hit.contains pos) then
      return false
  return true

#guard check song && check fractional && check { song with origin := 101/3 }

private def base : Tempo := { bpm := 120, ticksPerMinute := 60000 }
private def changes : Timeline Rat Rat := [⟨6,240⟩,⟨4,135⟩,⟨4,60⟩]
private def chart := (base.toMap.change 4 60).change 6 240

#guard chart.timeAt 4 == 2000 && chart.timeAt 6 == 4000 && chart.timeAt 7 == 4250
#guard (chart.prompt? true observe hit).map (fun p =>
  (p.start,p.target.first,p.target.last,p.stop)) == some (1500,1875,2250,3000)
#guard (chart.change 3 120).timeAt 7 == 3500
#guard (chart.change 6 120).timeAt 7 == 4500
#guard (base.toMap.schedule []).toOption.map (·.timeAt 4) == some 2000

#guard match base.toMap.schedule [⟨6,0⟩,⟨1,120⟩,⟨1,-1⟩] with
  | .error bad => bad == [⟨6,0⟩,⟨1,-1⟩]
  | .ok _ => false

private def cross := song.toMap.change (1/2) 120
#guard cross.timeAt 1 == 30000/137 + 250
#guard cross.due 1 == 469
#guard cross.beatAt 219 == 1/2 + (219 - 30000/137)/500
#guard (cross.window? (Tempo.around (1/2) 0)).isNone
#guard (cross.window? (Tempo.around (1/2) (1/4))).map (fun w =>
  (w.first,w.last)) == some (110,343)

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

end GamelibTest.Rhythm
