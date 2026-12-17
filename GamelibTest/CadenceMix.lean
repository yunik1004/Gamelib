import Gamelib.Time.TrackPeak.Search
import Gamelib.Time.TrackBookings

namespace GamelibTest.CadenceMix
open Gamelib Gamelib.Cadence

private def delayed : Cycle := ⟨3,4,by decide⟩

private def bus (k : String) := if k == "flash" then "visual" else "audio"
private def length (k : String) := if k == "bell" then 6 else 2
private def clips := ["bell","flash","tap","bell"]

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
example (target : Nat) : mix.firstDemand target = none ↔ mix.peakDemand < target :=
  mix.firstDemand_eq_none_iff target
#guard mix.demand 21 == 2 && mix.demand 22 == 0
#guard (Booking.channels "audio" (Cadence.bookings rhythm clips bus (fun _ => 1)
  ⟨0,10,by decide⟩)).length == 2
#guard (Mix.onBus clips rhythm bus length "absent").peakDemand == 0

#guard
  let many := Mix.onBus (List.range 5000) (fun _ => delayed) (fun _ => ()) (fun _ => 1) ()
  many.period == 4 && many.keys.length == 5000

-- Use distinct keys directly to isolate the totals from onBus deduplication.
private def choir : Mix Nat :=
  ⟨List.range 50000,fun _ => delayed,fun _ => 1,4,by decide,fun _ _ => Nat.dvd_refl _⟩

#guard choir.startCount == 50000 && choir.upperBound == 50000
#guard choir.demand 3 == 50000 && choir.demand 4 == 0
#guard choir.baseline 3 == 0 && choir.settled == 4
#guard
  let sustained := {choir with duration := fun _ => 9}
  sustained.baseline 3 == 50000 && sustained.baseline 7 == 100000 && sustained.settled == 12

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
  m.peakDemand == peak && m.demand m.peakTick == peak && m.demand m.peakTickByPhase == peak &&
    m.demand m.peakTickByOverlap == peak && peak ≤ m.upperBound &&
    m.firstPeakTick == loads.idxOf peak &&
    (List.range (peak+2)).all fun threshold =>
      let expected := ticks.find? (fun t => threshold ≤ loads[t]!)
      m.firstDemand threshold == expected && m.firstDemandByPhase threshold == expected &&
        m.firstDemandByOverlap threshold == expected &&
        m.firstOverload? threshold == ticks.find? (fun t => threshold < loads[t]!)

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
#guard offsetMix.firstOverload? 0 == some 0
#guard offsetMix.firstOverload? 1 == some (500000004 * 1000000007)
#guard offsetMix.firstOverload? 2 == none
#guard offsetMix.firstDemand 2 == some (500000004 * 1000000007)
#guard offsetMix.firstDemand 3 == none
#guard (Mix.onBus [true,false] offsetCycles (fun _ => ())
  (fun k => (offsetCycles k).period * 3 + 1) ()).peakDemand == 8

private def staggered := Mix.onBus [true,false]
  (fun k => if k then ⟨0,4,by decide⟩ else ⟨1,6,by decide⟩)
  (fun _ => ()) (fun _ => 2) ()
#guard staggered.alignedStarts.isNone
#guard staggered.peakDemand == 2 && staggered.firstDemand 2 == some 1

private def longCycles (k : Bool) : Cycle :=
  if k then ⟨0,1000000008,by decide⟩ else ⟨1,1000000010,by decide⟩
private def longMix := Mix.onBus [true,false] longCycles (fun _ => ())
  (fun k => 3 * (longCycles k).period + 2) ()
#guard longMix.alignedStarts.isNone
#guard longMix.startCount == 1000000009
#guard Cycle.Pulse.combinations longMix.peakPulses == 4
#guard longMix.peakDemand == 8
#guard longMix.firstDemand 8 == some (1000000008 * 500000004)

private def checkPair (m : Mix Bool) (peak tick : Nat) (answers : List (Option Nat)) :=
  m.peakDemand == peak && m.firstPeakTick == tick &&
    (List.range answers.length).map m.firstDemand == answers &&
    (List.range (answers.length - 1)).map m.firstOverload? == answers.drop 1

-- Neither start phases nor the product of peak widths fit a direct scan.
-- Demand climbs through four initial starts before either clip expires.
-- At repeat k the first clip's last extra tick meets the second clip's start.
#guard
  let p := 10^12
  let k := 3 * 10^11
  let w := 10^9
  let offset := 2*k + w - 1
  let hit := k*p + offset
  let cycles := fun a : Bool =>
    if a then (⟨0,p+2,by decide⟩ : Cycle) else ⟨offset,p,by decide⟩
  let m := Mix.onBus [true,false] cycles (fun _ => ()) (fun a => 2*(cycles a).period + w) ()
  m.alignedStarts.isNone && m.startCount < Cycle.Pulse.combinations m.peakPulses &&
    checkPair m 6 hit [some 0,some 0,some offset,some (p+2),some (p+offset),
      some (2*(p+2)),some hit,none]

-- Extra copies occupy opposite halves modulo 2*w. Each track keeps one
-- copy playing after its first start, so the two-track peak is three.
#guard
  let w := 10^9
  let p := 2*w*10^12
  let cycles := fun a : Bool =>
    if a then (⟨0,p+2*w,by decide⟩ : Cycle) else ⟨w,p,by decide⟩
  let m := Mix.onBus [false,true] cycles (fun _ => ()) (fun a => (cycles a).period + w) ()
  m.alignedStarts.isNone && m.startCount < Cycle.Pulse.combinations m.peakPulses &&
    checkPair m 3 (p+w) [some 0,some 0,some w,some (p+w),none,none]

-- Keep silent tracks in the key list, bypassing the filtering in onBus.
#guard
  let m : Mix Bool := ⟨[true,false],fun _ => ⟨3,4,by decide⟩,
    fun a => if a then 0 else 5,4,by decide,fun _ _ => Nat.dvd_refl _⟩
  checkPair m 2 7 [some 0,some 3,some 7,none] &&
    checkPair {m with duration := fun _ => 0} 0 0 [some 0,none,none]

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
  m.peakDemand == peak && m.demand m.peakTick == peak && m.demand m.peakTickByPhase == peak &&
    (List.range (peak+2)).all fun threshold =>
      let expected := ticks.find? (fun t => threshold ≤ loads[t]!)
      m.firstDemand threshold == expected && m.firstDemandByPhase threshold == expected &&
        m.firstDemandByOverlap threshold == expected &&
        m.firstOverload? threshold == ticks.find? (fun t => threshold < loads[t]!)

example : ((List.range 6).all fun offset => (List.range 4).all fun d =>
    (List.range 4).all fun e => (List.range 2).all fun x =>
      (List.range 2).all (compareSubsets offset d e x)) = true := by native_decide

example (m : Mix Nat) (target : Nat) :
    m.firstDemandByPhase target = m.firstDemandByOverlap target := by
  rw [← m.firstDemand_eq_byPhase,← m.firstDemand_eq_byOverlap]

example (m : Mix Nat) : m.demand m.peakTickByPhase = m.demand m.peakTickByOverlap := by
  rw [← m.peakDemand_eq_byPhase,← m.peakDemand_eq_byOverlap]

end GamelibTest.CadenceMix
