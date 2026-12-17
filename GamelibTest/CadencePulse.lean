import Gamelib.Time.Pulse

namespace GamelibTest.CadencePulse
open Gamelib

private def delayed : Cycle := ⟨3,4,by decide⟩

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

-- Every repeated cycle fires at 3 modulo 4. The last constraint delays
-- the first shared tick to 19, and an even tick is impossible at either end.
#guard
  let many := List.replicate 50000 delayed
  let even : Cycle := ⟨0,2,by decide⟩
  (Cycle.common (many ++ [⟨19,6,by decide⟩])).any (fun c => c.first == 19 && c.period == 12) &&
    (Cycle.common (even :: many)).isNone && (Cycle.common (many ++ [even])).isNone

-- The compiled shortcut preserves the public unfolding equation.
example (ps : List Cycle.Pulse) (h : Cycle.Pulse.combinations ps = 0) :
    Cycle.Pulse.firstCommon ps = none := by
  simp [Cycle.Pulse.firstCommon,h]

#guard Cycle.Pulse.firstCommon [] == some 0
#guard Cycle.Pulse.firstCommon [⟨⟨2,4,by decide⟩,0⟩] == none
#guard Cycle.Pulse.firstCommon [⟨⟨2,4,by decide⟩,2⟩,⟨⟨4,4,by decide⟩,2⟩] == none
#guard Cycle.Pulse.firstCommon [⟨⟨5,10^12,by decide⟩,10^12⟩,⟨⟨1,6,by decide⟩,1⟩] == some 7

-- The second pulse starts in a gap and stays active through the next start.
#guard Cycle.Pulse.firstCommon
  [⟨⟨0,10^12,by decide⟩,10^11⟩,⟨⟨2*10^11,2*10^12,by decide⟩,10^12⟩] == some (10^12)
-- Two half-open windows tile each period without sharing a tick.
#guard Cycle.Pulse.firstCommon
  [⟨⟨0,2*10^11,by decide⟩,10^11⟩,⟨⟨10^11,2*10^11,by decide⟩,10^11⟩] == none
-- Single-tick pulses first meet at 51 * 101 = 1 + 50 * 103.
#guard Cycle.Pulse.firstCommon [⟨⟨0,101,by decide⟩,1⟩,⟨⟨1,103,by decide⟩,1⟩] == some 5151

-- Each pair shares one phase, but no phase belongs to all three windows.
#guard
  let window := fun start => (⟨⟨start,3,by decide⟩,2⟩ : Cycle.Pulse)
  let a := window 0
  let b := window 1
  let c := window 2
  Cycle.Pulse.firstCommon [a,b] == some 1 && Cycle.Pulse.firstCommon [b,c] == some 2 &&
    Cycle.Pulse.firstCommon [a,c] == some 3 && Cycle.Pulse.firstCommon [a,b,c] == none

-- At index 5 the windows touch. At index 6 they share exactly one tick.
#guard
  let period := 10^12
  let width := 10^5
  Cycle.Pulse.firstCommon
    [⟨⟨0,period+1,by decide⟩,width⟩,⟨⟨width+5,period,by decide⟩,width⟩] ==
      some (6*period+width+5)

-- The first pulse drifts one tick per period. Its last active tick reaches
-- the second pulse's start at index k, with no earlier overlap.
#guard
  let period := 10^12
  let k := 6 * 10^11
  let width := 10^9
  let offset := k + width - 1
  let a : Cycle.Pulse := ⟨⟨0,period+1,by decide⟩,width⟩
  let b : Cycle.Pulse := ⟨⟨offset,period,by decide⟩,width⟩
  let shifted := {a with cycle := {a.cycle with first := a.cycle.first + a.cycle.period}}
  let hit := k * period + offset
  let gate : Cycle.Pulse := ⟨⟨0,3,by decide⟩,2⟩
  let continuous := fun start => (⟨⟨start,4,by decide⟩,5⟩ : Cycle.Pulse)
  a.nextOverlap b (hit+1) == some (hit+period) &&
    !a.hasOverlapBy b (hit-1) && a.hasOverlapBy b hit &&
    Cycle.Pulse.firstCommon [a,b] == some hit && Cycle.Pulse.firstCommon [b,a] == some hit &&
    Cycle.Pulse.firstCommon [a,b,a] == some hit &&
    Cycle.Pulse.firstCommon [a,shifted,b] == some hit &&
    Cycle.Pulse.firstCommon [a,b,gate] == some hit &&
    Cycle.Pulse.firstCommon [gate,b,a] == some hit &&
    Cycle.Pulse.firstCommon [continuous (hit-1),a,b] == some hit &&
    Cycle.Pulse.firstCommon [b,continuous (hit+1),a] == some (hit+period)

-- Every start keeps its phase modulo twice the width. The two windows
-- occupy opposite halves even though their periods differ.
#guard
  let width := 10^9
  let period := 2 * width * 10^12
  let a : Cycle.Pulse := ⟨⟨0,period + 2*width,by decide⟩,width⟩
  let b : Cycle.Pulse := ⟨⟨width,period,by decide⟩,width⟩
  let gate : Cycle.Pulse := ⟨⟨0,3,by decide⟩,2⟩
  Cycle.Pulse.firstCommon [a,b] == none && Cycle.Pulse.firstCommon [a,b,gate] == none

#guard
  let rows := fun width => (Cycle.Pulse.mk delayed width).residues.map fun c => (c.first,c.period)
  rows 0 == [] && rows 3 == [(3,4),(4,4),(5,4)] &&
    rows 4 == [(3,1)] && rows 5 == [(3,1)]

-- Both long lists produce at most one cycle.
#guard Cycle.Pulse.firstCommon (List.replicate 50000 ⟨delayed,1⟩) == some 3
#guard
  let silent : List Cycle.Pulse := List.replicate 50000 ⟨delayed,0⟩
  Cycle.Pulse.firstCommon silent == none && Cycle.Pulse.subsetCount silent == 1 &&
    (Cycle.Pulse.overlaps silent).map (fun (c,n) => (c.first,c.period,n)) == [(0,1,0)]

private def active (p : Cycle.Pulse) (t : Nat) :=
  p.cycle.first ≤ t && (t-p.cycle.first)%p.cycle.period < p.width

-- Preserve the start of a window in progress, including its pre-query ticks.
-- In a gap the next start becomes the first, and older windows disappear.
#guard
  let p : Cycle.Pulse := ⟨delayed,2⟩
  let q := p.fromTick 8
  (p.fromTick 2).cycle.first == 3 && (p.fromTick 7).cycle.first == 7 &&
    q.cycle.first == 7 && p.active 4 && !q.active 4 && q.active 7 && q.active 8 &&
    !q.active 9 && q.active 11 && (p.fromTick 9).cycle.first == 11 &&
    (({p with width := 0}).fromTick 7).cycle.first == 11

-- Uninterrupted coverage keeps the latest start even when copies overlap.
#guard [4,5].all fun width =>
  let p : Cycle.Pulse := ⟨delayed,width⟩
  let q := p.fromTick 10
  q.cycle.first == 7 && !q.active 6 && (List.range' 7 12).all q.active

-- One full period after the later of the query and first start covers
-- every phase. Enumerate starts directly, including overlapping copies.
private def scanNext (first n width t : Nat) :=
  let p : Cycle.Pulse := ⟨⟨first,n+1,by omega⟩,width⟩
  let ticks := List.range' t (first - t + n + 1)
  let later := p.fromTick t
  (List.range' t (n+2)).all (fun u => later.active u == active p u) &&
    p.nextActive t == ticks.find? fun u =>
      (List.range (u+1)).any fun i =>
        let start := first + i*(n+1)
        start ≤ u && u < start + width

#guard (List.range 6).all fun first => (List.range 6).all fun n =>
  (List.range 9).all fun width => (List.range 20).all (scanNext first n width)

#guard
  let p : Cycle.Pulse := ⟨⟨3,10^12,by decide⟩,10^11⟩
  let start := 3 + 10^60
  p.nextActive (start + 10^11 - 1) == some (start + 10^11 - 1) &&
    p.nextActive (start + 10^11) == some (start + 10^12) &&
    ({p with width := 0}).nextActive start == none

private def overlap (a b offset x y : Nat) :=
  let p : Cycle.Pulse := ⟨⟨1,a+1,by omega⟩,x⟩
  let q : Cycle.Pulse := ⟨⟨offset,b+1,by omega⟩,y⟩
  let horizon := max 1 offset + (a+1)*(b+1)
  let hit := (List.range horizon).find? (fun t => active p t && active q t)
  let boundary := hit.getD horizon
  let after := (List.range' (boundary+1) ((a+1)*(b+1))).find? (fun t => active p t && active q t)
  Cycle.Pulse.firstCommon [p,q] == hit &&
    p.nextOverlap q (max 1 offset) == hit && p.nextOverlap q (boundary+1) == after &&
    [0,max 1 offset,boundary-1,boundary].all fun t =>
      p.hasOverlapBy q t == hit.any (· ≤ t)

example : ((List.range 5).all fun a => (List.range 5).all fun b =>
    (List.range 5).all fun offset => (List.range 7).all fun x =>
      (List.range 7).all (overlap a b offset x)) = true := by native_decide

end GamelibTest.CadencePulse
