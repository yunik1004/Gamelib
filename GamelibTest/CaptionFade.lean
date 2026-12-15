import Gamelib.Presentation.CaptionFade
import Gamelib.Presentation.CaptionSchedule

namespace GamelibTest.CaptionFade
open Gamelib

private def panel : Caption.Panel String Char where
  limit := 1
  tokens := String.toList
  measure := List.length
  ticks := String.length

private def ink : Contrast := ⟨1,0,1/10,9/2⟩
private def ramp : Fade := ⟨12,12⟩
private def row : Caption String := ⟨0,"Vamos",Window.mk 100 117⟩
private def audit := panel.checkFades (fun _ => ink) (fun _ => ramp)

#guard panel.check [row] 5
#guard row.readableTicks ink ramp == 4
#guard !audit [row] 5
#guard audit [{row with slot := Window.mk 100 118}] 5
#guard !audit [{row with slot := Window.mk 100 118}] 4
#guard match panel.fadeIssues (fun _ => ink) (fun _ => ramp) [row] with
  | [.short r 4 5] => r.booking == 0
  | _ => false
#guard match panel.fadeIssues (fun _ => {ink with high := 1}) (fun _ => ramp) [row] with
  | [.noContrast r] => r.content == "Vamos"
  | _ => false
#guard (panel.withTextFade {ink with high := 1} ramp).isNone
#guard (panel.withTextFade ink ramp).any (fun p => p.ticks "Vamos" == 18)

-- Overlapping display slots still occupy lines outside the readable interval.
#guard !audit [{row with slot := Window.mk 100 118},{row with slot := Window.mk 117 135}] 5

private def cues : List (Caption Unit) := [⟨0,(),Window.mk 100 110⟩]
private def shared (extra : Nat) := do
  let timed ← panel.withTextFade ink ramp
  Caption.Panel.retimeTogether 0 extra
    [timed.onContent (fun _ => "Go"),timed.onContent (fun _ => "Vamos")] 5 cues

#guard (shared 7).isNone
#guard (shared 8).any fun rows =>
  rows.map (fun r => (r.slot.start,r.slot.stop)) == [(100,118)] &&
  ["Go","Vamos"].all fun s => audit (rows.map fun r => ⟨r.booking,s,r.slot⟩) 5

-- Compare the minimum full span with direct sampling of every candidate slot.
#guard Id.run do
  for rise in [:5] do
    for fall in [:5] do
      let f := Fade.mk rise fall
      for level in [(0 : Rat),1/3,7/12,1] do
        for i in [:12] do
          let len := i+1
          have pos : 0 < len := by omega
          let w := Window.mk 0 len pos
          let visible := ((List.range len).filter fun t => level ≤ f.gain w t).length
          for need in [:5] do
            let fits := rise ≤ len && fall ≤ len && need ≤ visible
            if decide (f.fullSpan level need ≤ len) != fits then return false
  return true

-- Both ramps clip to the slot. The peak falls from 1/2 to 1/3 when
-- the display grows from two ticks to three.
private def clipped : Caption.FadePanel String Char :=
  ⟨panel,fun _ => ⟨1,0,0,9⟩,fun _ => ⟨8,8⟩⟩
private def short : Caption String := ⟨0,"A",Window.mk 1 2⟩
private def solve := Caption.FadePanel.retimeTogether (C := String) (T := Char)
private def slots (xs : List (Caption String)) := xs.map fun r => (r.slot.start,r.slot.stop)

#guard (solve [clipped] 0 2 1 [short]).map slots == some [(1,3)]
#guard (solve [clipped] 0 0 1 [{short with slot := Window.mk 1 4}]).isNone
#guard (solve [clipped] 0 1 1 [{short with slot := Window.mk 1 4}]).map slots == some [(1,5)]
#guard (solve [] 0 0 0 [short]).map slots == some [(1,2)]
#guard (solve [clipped] 0 0 0 []).isSome
#guard (solve [clipped] 1 2 0 [short]).isNone

-- A bright scene after tick four forces the second row to start early.
-- The first row must give up its preferred extension to avoid crowding.
private def limited : Caption.FadePanel String Char :=
  {clipped with contrast := fun r => if r.slot.stop > 4 then ⟨1,0,1,9⟩ else ⟨1,0,0,9⟩}
private def late : Caption String := ⟨1,"B",Window.mk 3 4⟩
#guard (solve [clipped,limited] 1 1 1 [short,late]).map slots == some [(0,2),(2,4)]
#guard (solve [clipped,limited] 0 1 1 [short,late]).isNone

private def minimum := Caption.FadePanel.minimumTogether (C := String) (T := Char)
private def wide : Caption.FadePanel String Char :=
  {clipped with panel := {panel with measure := fun cs => 3 * cs.length}}

#guard (minimum [] 0 0 [short] 0).map Prod.fst == some 0
#guard (minimum [wide] 0 1 [short] 2).isNone
#guard (minimum [wide] 0 1 [short] 3).map Prod.fst == some 3
#guard (minimum [wide,limited] 1 1 [short,late] 1000000000).any fun (w,ys) =>
  w == 3 && slots ys == [(0,2),(2,4)]
#guard (Caption.Panel.minimumWhere 0 2 [panel] (fun r => r.slot.stop == 4) [short] 5).any
  fun (w,ys) => w == 1 && slots ys == [(1,4)]
#guard (Caption.Panel.minimumWhere 0 1 [panel] (fun r => r.slot.stop == 4) [short] 5).isNone

private def variants (r : Caption String) (lead linger : Nat) :=
  (List.range (min lead r.slot.start + 1)).flatMap fun early =>
    (List.range (linger+1)).map fun extra =>
      {r with slot := ⟨r.slot.start - early,r.slot.stop + extra,by have := r.slot.ordered; omega⟩}

#guard Id.run do
  for lead in [:3] do
    for linger in [:3] do
      for gap in [:5] do
        let second := {late with slot := Window.mk (2+gap) (3+gap) (by omega)}
        for tracks in [[clipped],[limited],[limited,clipped]] do
          let fits := fun rows => tracks.all fun t =>
            t.panel.checkFades t.contrast t.fade rows 1
          let feasible := (variants short lead linger).any fun a =>
            (variants second lead linger).any fun b => fits [a,b]
          let result := solve tracks lead linger 1 [short,second]
          if result.isSome != feasible || !result.all fits then return false
          let best := minimum tracks lead linger [short,second] 4
          if best.isSome != feasible || !best.all (fun (w,ys) => w == 1 && fits ys) then
            return false
  return true

-- Both neighbours are mandatory, leaving no room for either extension.
-- The center already meets the raw reading budget, but its fade needs more.
private def center : Caption String := ⟨0,"A",Window.mk 1000000000 1000000001⟩
private def leftRow : Caption String := ⟨1,"B",Window.mk 999999999 1000000000⟩
private def rightRow : Caption String := ⟨2,"C",Window.mk 1000000001 1000000002⟩
private def crowded : Caption.FadePanel String Char :=
  {clipped with fade := fun r => if r.booking == 0 then ⟨8,8⟩ else {}}

#guard (solve [crowded] (10^9) (10^9) 1 [center,rightRow,leftRow]).isNone
#guard (solve [crowded] 0 (10^9) 1 [center,rightRow]).isNone
#guard (solve [crowded] (10^9) 0 1 [center,leftRow]).isNone
#guard (solve [crowded] (10^9) (10^9) 1
  [center,rightRow,{leftRow with slot := Window.mk 999999998 999999999}]).map slots ==
    some [(999999999,1000000001),(1000000001,1000000002),(999999998,999999999)]
#guard (solve [{crowded with panel := {panel with limit := 2}}] 0 1 1
  [center,rightRow,leftRow]).isSome

-- A valid shorter row cannot make a later conflict worse. Placing
-- either neighbour first must not trigger a billion retries.
#guard (solve [crowded] (10^9) (10^9) 1 [leftRow,center,rightRow]).isNone
#guard (solve [crowded] (10^9) (10^9) 1 [rightRow,leftRow,center]).isNone
#guard (solve [crowded] (10^9) (10^9) 1 [rightRow,center,leftRow]).isNone
#guard (solve [crowded] (10^9) (10^9) 1 [leftRow,rightRow,center]).isNone
#guard (solve [crowded] (10^9) (10^9) 1 [center,leftRow,rightRow]).isNone

-- Compare unsorted inputs and rules that depend on both endpoints
-- against all possible pairs of slots, including nonminimal extensions.
#guard Id.run do
  for mask in [:16] do
    let allow := fun (r : Caption String) =>
      mask.testBit ((r.slot.start % 2) * 2 + r.slot.stop % 2)
    for lead in [:3] do
      for linger in [:3] do
        for need in [1,2,3] do
          let p := {panel with ticks := fun _ => need}
          let possible := (variants short lead linger).any fun a =>
            (variants late lead linger).any fun b =>
              allow a && allow b && p.check [a,b] 1
          for input in [[short,late],[late,short]] do
            let result := Caption.Panel.retimeWhere lead linger [p] 1 allow input
            if result.isSome != possible then return false
            if !result.all (fun ys => ys.all allow && p.check ys 1) then return false
  return true

end GamelibTest.CaptionFade
