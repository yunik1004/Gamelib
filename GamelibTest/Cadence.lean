import Gamelib.Time.TrackPeak.Channels
import Gamelib.Time.Tracks

namespace GamelibTest.Cadence
open Gamelib Gamelib.Cadence

private def delayed : Cycle := ⟨3,4,by decide⟩

#guard (Cycle.mk 0 1 (by decide)).indexAt? 0 == some 0
#guard delayed.nextTick 0 == 3
#guard delayed.waitTicks 0 == 3
#guard delayed.waitTicks 3 == 0
#guard delayed.waitTicks 4 == 3
#guard delayed.nextTick (4 + 4 * 10^30) == 7 + 4 * 10^30
#guard delayed.indexAt? 2 == none
#guard delayed.indexAt? 3 == some 0
#guard delayed.indexAt? 4 == none
#guard delayed.indexAt? (3 + 4 * 10^30) == some (10^30)
#guard delayed.indices ⟨3,11,by decide⟩ == [0,1]
#guard delayed.indices ⟨4,7,by decide⟩ == []

private def tracks : Tracks String String where
  keys := ["flash","chime","flash"]
  schedule
    | "flash" => {byTick := [⟨"start",0,1⟩,⟨"third",2,9⟩]}
    | _ => {after := [⟨"ready",0,2⟩,⟨"second",1,6⟩],byTick := [⟨"start",0,3⟩]}

private def render (t : Timing String) (w : Window) :=
  (t.events tracks.keys w).map fun e => (e.atTime,e.event)

#guard tracks.conflict.isNone
#guard (tracks.fit (fun _ => 1) 8).any fun t =>
  t.period == 4 && t.first "flash" == 1 && t.first "chime" == 3 &&
    render t ⟨3,11,by decide⟩ == [(3,"chime",0),(5,"flash",1),(7,"chime",1),(9,"flash",2)] &&
    render t ⟨10^12,10^12+4,by decide⟩ ==
      [(10^12+1,"flash",250000000000),(10^12+3,"chime",250000000000)]

private def tied : Timing String := ⟨2,fun _ => 0,by decide⟩
#guard render tied ⟨0,4,by decide⟩ ==
  [(0,"flash",0),(0,"chime",0),(2,"flash",1),(2,"chime",1)]
#guard render tied ⟨0,3,by decide⟩ ++ render tied ⟨3,9,by decide⟩ == render tied ⟨0,9,by decide⟩

private def clash : Tracks String String :=
  {tracks with schedule := fun k =>
    if k == "chime" then {after := [⟨"second",1,7⟩],byTick := [⟨"start",0,3⟩]}
    else tracks.schedule k}
#guard clash.conflict == some ("chime","flash")
#guard (clash.fit (fun _ => 1) 4).isNone
private def broken : Tracks Nat Nat := ⟨[1],fun _ => {byTick := [⟨0,0,0⟩]}⟩
#guard broken.conflict == some (1,1)
#guard (({broken with keys := []} : Tracks Nat Nat).fit (fun _ => 0) 0).any fun t => t.period == 1

private def checkWindow (d p a width : Nat) :=
  let c : Cycle := ⟨d,p+1,by omega⟩
  let w : Window := ⟨a,a+width+1,by omega⟩
  c.indices w == (List.range w.stop).filter fun i => w.active (c.due i)

example : ((List.range 6).all fun d => (List.range 6).all fun p =>
    (List.range 12).all fun a => (List.range 8).all (checkWindow d p a)) = true := by native_decide

-- The last deadline is at most six, so a period above six cannot fit.
private def compare (a b x y : Nat) :=
  let plan : Tracks Bool Unit := ⟨[false,true],fun k =>
    if k then {after := [⟨(),1,x⟩],byTick := [⟨(),0,2⟩,⟨(),1,y⟩]}
    else {after := [⟨(),0,a⟩],byTick := [⟨(),1,b⟩]}⟩
  let options := List.range' 1 6
  let cost := fun n => (n-3)+(3-n)
  let possible := options.filterMap fun p => do
    let l ← (options.filter fun d => a < d && d+p ≤ b).minOn? cost
    let r ← (options.filter fun d => x < d+p && d ≤ 2 && d+p ≤ y).minOn? cost
    return (p,l,r)
  let best := possible.minOn? (fun z => cost z.1)
  let found := (plan.fit (fun _ => 3) 3).map fun t => (t.period,t.first false,t.first true)
  found == best && plan.conflict.isSome == possible.isEmpty

example : ((List.range 7).all fun a => (List.range 7).all fun b =>
    (List.range 7).all fun x => (List.range 7).all (compare a b x)) = true := by native_decide

-- Count the starts whose half-open intervals contain each tick.
private def copyCounts (n : Nat) : Bool :=
  let c : Cycle := ⟨n % 4, n / 4 % 5 + 1, by omega⟩
  let duration := n / 20
  let counts := (List.range 24).map fun t =>
    ((List.range (t+1)).filter fun i => c.due i ≤ t && t < c.due i + duration).length
  (List.range 24).all (fun t => c.activeCopies duration t == counts[t]!) &&
    c.peakCopies duration == counts.foldl max 0

#guard (List.range 260).all copyCounts
#guard (Cycle.mk 1 4 (by decide)).activeCopies (10^12) (10^15) == 250000000000

private def music : Timing String := ⟨4,fun k => if k == "bell" then 1 else 3,by decide⟩
private def bus (k : String) := if k == "flash" then "visual" else "audio"
private def length (k : String) := if k == "bell" then 6 else 2
private def clips := ["bell","flash","tap","bell"]
private def segment := music.bookings clips bus length ⟨6,10,by decide⟩

#guard segment.map (fun b => (b.task,b.slot.start,b.slot.stop)) ==
  [(("bell",0),6,7),(("bell",1),6,10),(("bell",2),9,10),
   (("flash",1),7,9),(("tap",1),7,9)]
#guard Capacity.activeAt "audio" segment 6 == [("bell",0),("bell",1)]
#guard Capacity.activeAt "audio" segment 7 == [("bell",1),("tap",1)]
#guard (Capacity.activeAt "audio" segment 10).isEmpty
#guard (Booking.channels "audio" segment).length == 2
#guard (Booking.channels "visual" segment).length == 1
#guard (music.bookings clips bus (fun _ => 0) ⟨0,10,by decide⟩).isEmpty
#guard music.demand ["bell"] bus (fun _ => 10^12) "audio" (10^12) == 250000000000
#guard (music.bookings ["bell"] bus length ⟨10^12+1,10^12+2,by decide⟩).map Booking.task ==
  [("bell",249999999999),("bell",250000000000)]

-- Enumerate every earlier start independently and compare each tick to
-- the clipped bookings, the direct demand and the channel allocation.
private def playback (p a x y : Nat) :=
  let timing : Timing Bool := ⟨p+1,fun k => if k then 2 else 0,by omega⟩
  let keys := [false,true,false]
  let size := fun k : Bool => if k then y else x
  let w : Window := ⟨a,a+4,by omega⟩
  let jobs := timing.bookings keys (fun _ => ()) size w
  let ticks := List.range' a 4
  let expected := fun t => [false,true].flatMap fun k =>
    (List.range (t+1)).filterMap fun i =>
      let start := (if k then 2 else 0) + i*(p+1)
      if start ≤ t && t < start + size k then some (k,i) else none
  let peak := (ticks.map fun t => (expected t).length).foldl max 0
  (Booking.channels () jobs).length == peak && ticks.all fun t =>
    Capacity.activeAt () jobs t == expected t &&
    timing.demand keys (fun _ => ()) size () t == (expected t).length

example : ((List.range 4).all fun p => (List.range 8).all fun a =>
    (List.range 7).all fun x => (List.range 7).all (playback p a x)) = true := by native_decide

#guard music.peakDemand clips bus length "audio" == 2
#guard music.firstOverload? clips bus length "audio" 1 == some 3
#guard music.firstOverload? clips bus length "audio" 2 == none
#guard music.firstOverload? clips bus length "empty" 0 == none
#guard music.firstDemand clips bus length "audio" 2 == some 3
#guard music.firstDemand clips bus length "audio" 3 == none
#guard music.firstDemand clips bus length "visual" 1 == some 3
#guard music.firstDemand clips bus length "empty" 0 == some 0
#guard music.firstDemand clips bus length "empty" 1 == none
#guard music.firstPeakTick clips bus length "empty" == 0
#guard music.firstPeakTick clips bus length "audio" == 3
#guard music.peakDemand [] bus length "audio" == 0
#guard music.peakDemand ["bell"] bus (fun _ => 10^12) "audio" == 250000000000
#guard music.firstDemand ["bell"] bus (fun _ => 10^12) "audio" 250000000000 ==
  some 999999999997

example (limit : Nat) :
    music.firstDemand clips bus length "audio" (limit + 1) = none ↔
      ∀ w, (Booking.channels "audio" (music.bookings clips bus length w)).length ≤ limit := by
  rw [Timing.firstDemand_eq_none_iff, Nat.lt_succ_iff, Timing.peakDemand_le_iff]

private def sparse : Timing Nat := ⟨10^12,fun k => 10^15+k,by decide⟩
#guard sparse.firstDemand [0,1] id (fun _ => 0) 0 1 == none
#guard sparse.firstDemand [0,1] (fun _ => ()) (fun _ => 2) () 2 == some (10^15+1)
#guard sparse.peakDemand [0,1] (fun _ => ()) (fun _ => 1) () == 1

-- Each first clip ends by tick 10. Inspect another complete cycle
-- after that tick and compare all demand thresholds through peak + 1.
private def lifetime (p a x y : Nat) :=
  let timing : Timing Bool := ⟨p+1,fun k => if k then a else 0,by omega⟩
  let keys := [true,false,true]
  let size := fun k : Bool => if k then y else x
  let jobs := timing.bookings keys (fun _ => ()) size ⟨0,11+p,by omega⟩
  let loads := (List.range (11+p)).map fun t => (Capacity.activeAt () jobs t).length
  let peak := loads.foldl max 0
  timing.peakDemand keys (fun _ => ()) size () == peak &&
    timing.firstPeakTick keys (fun _ => ()) size () == loads.idxOf peak &&
    (List.range (peak+2)).all fun target =>
      timing.firstOverload? keys (fun _ => ()) size () target ==
        (List.range loads.length).find? (fun t => target < loads[t]!) &&
      timing.firstDemand keys (fun _ => ()) size () target ==
        (List.range loads.length).find? (fun t => target ≤ loads[t]!)

example : ((List.range 4).all fun p => (List.range 5).all fun a =>
    (List.range 7).all fun x => (List.range 7).all (lifetime p a x)) = true := by native_decide

end GamelibTest.Cadence
