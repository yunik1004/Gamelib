import Gamelib.Interaction.Rhythm.Tempo

namespace GamelibTest.Rhythm.Tempo
open Gamelib

private def song : Tempo := { bpm := 137, ticksPerMinute := 60000 }
private def hit : Interval Rat := ⟨15/4,17/4,by grind⟩

#guard (Tempo.ofBpm? 0 60000).isNone
#guard (Tempo.ofBpm? (-60) 60000).isNone
#guard (Tempo.ofBpm? 120 0).isNone
#guard (Tempo.ofBpm? (241/2) 60000).isSome
#guard (song.window? (Tempo.around 4 (1/4))).map (·.first) == some 1643
#guard song.due 137 == 60000 && song.due 137000 == 60000000
#guard song.due 1 == 438 && song.due 2 == 876
#guard (song.window? ⟨1,1,by decide⟩).isNone
#guard (song.window? ⟨-2,-1,by decide⟩).isNone
#guard (song.window? ⟨-1,0,by decide⟩).map (fun w => (w.first,w.last)) == some (0,0)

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
private def chart := (base.toMap.change 4 60).change 6 240

#guard chart.timeAt 4 == 2000 && chart.timeAt 6 == 4000 && chart.timeAt 7 == 4250

#guard (chart.change 3 120).timeAt 7 == 3500
#guard (chart.change 6 120).timeAt 7 == 4500
#guard (base.toMap.schedule []).toOption.map (·.timeAt 4) == some 2000

#guard match base.toMap.schedule [⟨6,0⟩,⟨1,120⟩,⟨1,-1⟩] with
  | .error bad => bad == [⟨6,0⟩,⟨1,-1⟩]
  | .ok _ => false

-- An invalid row still rejects the chart if a later row replaces its BPM.
#guard match base.toMap.schedule [⟨1,0⟩,⟨1,120⟩,⟨-1,-1⟩,⟨1,0⟩] with
  | .error bad => bad == [⟨1,0⟩,⟨-1,-1⟩,⟨1,0⟩]
  | .ok _ => false

-- Three rows, each at one of three beats with one of three rates.
-- Integrate half-beat steps directly in input order without sorting.
private def compareSchedule (code : Nat) : Bool := Id.run do
  let rows : Timeline Rat Rat := (List.range 3).map fun i =>
    let k := code / 9^i % 9
    ⟨((k%3 : Nat) : Rat) - 1, if k < 3 then 60 else if k < 6 then 120 else 241/2⟩
  let .ok clock := fractional.toMap.schedule rows | return false
  if clock.ticksPerMinute != fractional.ticksPerMinute then return false
  let mut rate := fractional.bpm
  let mut tick := fractional.timeAt (-3/2)
  for i in List.range 9 do
    let beat := ((i : Rat)-3)/2
    if clock.timeAt beat != tick || clock.beatAtTime tick != beat then return false
    for row in rows do
      if row.atTime == beat then rate := row.event
    tick := tick + 30000/rate
  return true

#guard (List.range 729).all compareSchedule

-- Exercise early and late segments of a long chart in both directions.
private def longChart : Bool := Id.run do
  let rows : Timeline Rat Rat := (List.range 8192).reverse.map fun (i : Nat) =>
    ⟨i,if i%2 == 0 then 120 else 60⟩
  let .ok clock := base.toMap.schedule rows | return false
  for i in List.range 4096 do
    let beat := (i : Rat)*2 + 1/2
    let tick := (i : Rat)*1500 + 250
    if clock.timeAt beat != tick || clock.beatAtTime tick != beat then return false
  return true

#guard longChart

private def repeated : Timeline Rat Rat :=
  List.replicate 8192 ⟨1,60⟩ ++ [⟨1,240⟩]

#guard match base.toMap.schedule repeated with
  | .error _ => false
  | .ok m => m.timeAt 1 == 500 && m.timeAt 2 == 750 && m.beatAtTime 625 == 3/2

private def cross := song.toMap.change (1/2) 120
#guard cross.timeAt 1 == 30000/137 + 250
#guard cross.due 1 == 469
#guard cross.beatAt 219 == 1/2 + (219 - 30000/137)/500
#guard (cross.window? (Tempo.around (1/2) 0)).isNone
#guard (cross.window? (Tempo.around (1/2) (1/4))).map (fun w =>
  (w.first,w.last)) == some (110,343)

private def bars : BeatGrid := {step := 4}
private def offbeats : BeatGrid := {first := 1/2,step := 1}
private def triplets : BeatGrid := {step := 1/3}

#guard bars.waitTicks chart 2000 == 0
#guard bars.waitTicks chart 2001 == 2499
#guard bars.nextTick chart 2000 == 2000
#guard bars.nextTick chart 2001 == 4500
#guard offbeats.nextTick chart 2000 == 2500
#guard triplets.nextTick song.toMap 146 == 146
#guard triplets.nextTick song.toMap 147 == 292
#guard (triplets.events chart 2000 3001).map (fun x => (x.atTime,x.event)) ==
  [(2000,12),(2334,13),(2667,14),(3000,15)]
#guard (bars.indices chart 2001 4500).isEmpty
#guard (bars.indices chart 4500 2000).isEmpty
#guard (bars.indices chart 4500 4500).isEmpty
#guard bars.count base.toMap 0 (2000*10^30) == 10^30
#guard bars.indices base.toMap (2000*10^30) (2000*10^30+1) == [10^30]

private def fast : Tempo := {bpm := 120,ticksPerMinute := 60,origin := -1}
#guard triplets.indices fast.toMap 0 1 == List.range 7
#guard triplets.indices fast.toMap 1 2 == List.range' 7 6
#guard (triplets.events fast.toMap 0 1 ++ triplets.events fast.toMap 1 2) ==
  triplets.events fast.toMap 0 2

-- Enumerate a bounded chart directly and compare every short buffer.
private def compareGrid (g : BeatGrid) (m : TempoMap) (limit n : Nat) :=
  let due := (List.range limit).map fun i => m.due (g.beat i)
  (List.range n).all fun t =>
    let expected := due.zipIdx.filter fun p => t ≤ p.1 && p.1 < t+37
    (g.events m t (t+37)).map (fun e => (e.atTime,e.event)) == expected &&
      (due.find? (· ≥ t)) == some (g.nextTick m t) &&
      (due.find? (· ≥ t)).map (· - t) == some (g.waitTicks m t)

#guard compareGrid triplets chart 28 4600
#guard compareGrid offbeats song.toMap 16 5000
#guard compareGrid triplets fast.toMap 400 28

end GamelibTest.Rhythm.Tempo
