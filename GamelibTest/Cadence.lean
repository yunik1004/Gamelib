import Gamelib.Time.TrackPeak
import Gamelib.Time.TrackBookings
import Gamelib.Time.Tracks

namespace GamelibTest.Cadence
open Gamelib Gamelib.Cadence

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
#guard music.firstDemand clips bus length "audio" 2 == some 3
#guard music.firstDemand clips bus length "audio" 3 == none
#guard music.firstDemand clips bus length "visual" 1 == some 3
#guard music.firstDemand clips bus length "empty" 0 == some 0
#guard music.firstDemand clips bus length "empty" 1 == none
#guard music.peakDemand [] bus length "audio" == 0
#guard music.peakDemand ["bell"] bus (fun _ => 10^12) "audio" == 250000000000
#guard music.firstDemand ["bell"] bus (fun _ => 10^12) "audio" 250000000000 ==
  some 999999999997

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
    (List.range (peak+2)).all fun target =>
      timing.firstDemand keys (fun _ => ()) size () target ==
        (List.range loads.length).find? (fun t => target ≤ loads[t]!)

example : ((List.range 4).all fun p => (List.range 5).all fun a =>
    (List.range 7).all fun x => (List.range 7).all (lifetime p a x)) = true := by native_decide

private def rhythm : String → Cycle
  | "bell" => ⟨1,4,by decide⟩
  | "tap" => ⟨3,6,by decide⟩
  | _ => ⟨0,1000000007,by decide⟩

private def mix := Mix.onBus ("silent" :: clips) rhythm bus
  (fun k => if k == "silent" then 0 else 1) "audio"
#guard mix.period == 12 && mix.startCount == 5
#guard mix.peakDemand == 2 && mix.firstDemand 2 == some 9
#guard mix.firstDemand 3 == none
#guard mix.firstDemand 0 == some 0
#guard mix.demand 21 == 2 && mix.demand 22 == 0
#guard (Booking.channels "audio" (Cadence.bookings rhythm clips bus (fun _ => 1)
  ⟨0,10,by decide⟩)).length == 2
#guard (Mix.onBus clips rhythm bus length "absent").peakDemand == 0

private def primeCycles (k : Bool) : Cycle :=
  if k then ⟨0,1000000007,by decide⟩ else ⟨0,1000000009,by decide⟩
#guard (Mix.onBus [true,false] primeCycles (fun _ => ()) (fun _ => 1) ()).startCount ==
  2000000016
#guard (Mix.onBus [true,false] primeCycles (fun _ => ()) (fun _ => 1) ()).firstDemand 2 == some 0

-- The first clips end by tick 8. Check a full product of the periods
-- after that point against independent enumeration of every start.
private def mixed (p q a x y : Nat) :=
  let cycles := fun k : Bool =>
    if k then (⟨a,p+1,by omega⟩ : Cycle) else ⟨0,q+1,by omega⟩
  let size := fun k : Bool => if k then x else y
  let m := Mix.onBus [false,true,false] cycles (fun _ => ()) size ()
  let ticks := List.range (9+(p+1)*(q+1))
  let loads := ticks.map fun t =>
    let count := fun start period len =>
      ((List.range (t+1)).filter fun u =>
        start ≤ u && (u-start)%period == 0 && t < u + len).length
    count a (p+1) x + count 0 (q+1) y
  let peak := loads.foldl max 0
  m.peakDemand == peak && m.demand m.peakTick == peak &&
    (List.range (peak+2)).all fun threshold =>
      m.firstDemand threshold == ticks.find? (fun t => threshold ≤ loads[t]!)

example : ((List.range 4).all fun p => (List.range 4).all fun q =>
    (List.range 4).all fun a => (List.range 6).all fun x =>
      (List.range 6).all (mixed p q a x)) = true := by native_decide

private def offsetCycles (k : Bool) : Cycle :=
  if k then ⟨0,1000000007,by decide⟩ else ⟨1,1000000009,by decide⟩
private def offsetMix := Mix.onBus [true,false] offsetCycles (fun _ => ()) (fun _ => 1) ()
#guard offsetMix.peakDemand == 2
#guard offsetMix.firstDemand 1 == some 0
#guard (Mix.onBus [true,false] (fun k => {offsetCycles k with first := if k then 19 else 23})
  (fun _ => ()) (fun _ => 1) ()).firstDemand 1 == some 19
#guard offsetMix.firstDemand 2 == some (500000004 * 1000000007)
#guard offsetMix.firstDemand 3 == none
#guard (Mix.onBus [true,false] offsetCycles (fun _ => ())
  (fun k => (offsetCycles k).period * 3 + 1) ()).peakDemand == 8

private def staggered := Mix.onBus [true,false]
  (fun k => if k then ⟨0,4,by decide⟩ else ⟨1,6,by decide⟩)
  (fun _ => ()) (fun _ => 2) ()
#guard staggered.alignedStarts.isNone
#guard staggered.peakDemand == 2 && staggered.firstDemand 2 == some 1

private def fires (c : Cycle) (t : Nat) : Bool :=
  c.first ≤ t && (t - c.first) % c.period == 0

private def compareCycles (x y a b : Nat) :=
  let left : Cycle := ⟨x,a+1,by omega⟩
  let right : Cycle := ⟨y,b+1,by omega⟩
  let both := left.intersect right
  let ticks := List.range (max x y + 2*(a+1)*(b+1))
  let simultaneous := fun t => fires left t && fires right t
  both.map Cycle.first == ticks.find? simultaneous &&
    ticks.all fun t => both.any (fun c => fires c t) == simultaneous t

example : ((List.range 8).all fun x => (List.range 8).all fun y =>
    (List.range 8).all fun a => (List.range 8).all (compareCycles x y a)) = true := by native_decide

#guard (Cycle.common []).any fun c => c.first == 0 && c.period == 1
#guard (Cycle.common [⟨1,4,by decide⟩,⟨3,6,by decide⟩,⟨0,5,by decide⟩]).any
  fun c => c.first == 45 && c.period == 60
#guard (Cycle.common [⟨1,4,by decide⟩,⟨3,6,by decide⟩,⟨0,2,by decide⟩]).isNone

private def longCycles (k : Bool) : Cycle :=
  if k then ⟨0,1000000008,by decide⟩ else ⟨1,1000000010,by decide⟩
private def longMix := Mix.onBus [true,false] longCycles (fun _ => ())
  (fun k => 3 * (longCycles k).period + 2) ()
#guard longMix.alignedStarts.isNone
#guard longMix.startCount == 1000000009
#guard Cycle.Pulse.combinations longMix.peakPulses == 4
#guard longMix.peakDemand == 8
#guard longMix.firstDemand 8 == some (1000000008 * 500000004)

#guard Cycle.Pulse.firstCommon [] == some 0
#guard Cycle.Pulse.firstCommon [⟨⟨2,4,by decide⟩,0⟩] == none
#guard Cycle.Pulse.firstCommon [⟨⟨2,4,by decide⟩,2⟩,⟨⟨4,4,by decide⟩,2⟩] == none
#guard Cycle.Pulse.firstCommon [⟨⟨5,10^12,by decide⟩,10^12⟩,⟨⟨1,6,by decide⟩,1⟩] == some 7

private def active (p : Cycle.Pulse) (t : Nat) :=
  p.cycle.first ≤ t && (t-p.cycle.first)%p.cycle.period < p.width

private def overlap (a b offset x y : Nat) :=
  let p : Cycle.Pulse := ⟨⟨1,a+1,by omega⟩,x⟩
  let q : Cycle.Pulse := ⟨⟨offset,b+1,by omega⟩,y⟩
  let ticks := List.range (max 1 offset + (a+1)*(b+1))
  Cycle.Pulse.firstCommon [p,q] == ticks.find? (fun t => active p t && active q t)

example : ((List.range 5).all fun a => (List.range 5).all fun b =>
    (List.range 5).all fun offset => (List.range 7).all fun x =>
      (List.range 7).all (overlap a b offset x)) = true := by native_decide

-- The extra copies occupy opposite parities, so only one can play at once.
private def alternating := Mix.onBus [true,false] longCycles (fun _ => ())
  (fun k => 3 * (longCycles k).period + 1) ()

#guard alternating.startCount == 1000000009 && alternating.overlapCount == 4
#guard alternating.upperBound == 8 && alternating.peakDemand == 7
#guard (List.range 9).map alternating.firstDemand ==
  [some 0,some 0,some 1,some 1000000008,some 1000000011,some 2000000016,
   some 2000000021,some 3000000024,none]

private def compareSubsets (offset d e x y : Nat) :=
  let cycles := fun k : Bool =>
    if k then (⟨0,6,by decide⟩ : Cycle) else ⟨offset,10,by decide⟩
  let size := fun k : Bool => if k then d*6+x+1 else e*10+y+1
  let m := Mix.onBus [true,false] cycles (fun _ => ()) size ()
  let ticks := List.range 70
  let loads := ticks.map fun t =>
    let count := fun start period len =>
      ((List.range (t+1)).filter fun u =>
        start ≤ u && (u-start)%period == 0 && t < u + len).length
    count 0 6 (size true) + count offset 10 (size false)
  let peak := loads.foldl max 0
  m.peakDemand == peak && m.demand m.peakTick == peak &&
    (List.range (peak+2)).all fun threshold =>
      m.firstDemand threshold == ticks.find? (fun t => threshold ≤ loads[t]!)

example : ((List.range 6).all fun offset => (List.range 4).all fun d =>
    (List.range 4).all fun e => (List.range 2).all fun x =>
      (List.range 2).all (compareSubsets offset d e x)) = true := by native_decide

end GamelibTest.Cadence
