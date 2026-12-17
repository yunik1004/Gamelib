import Gamelib.Presentation.CaptionLayers
import Gamelib.Presentation.CaptionSchedule.Solver

namespace GamelibTest.CaptionLayers
open Gamelib

private def panel : Caption.Panel String Char where
  limit := 1
  tokens := String.toList
  measure := List.length
  ticks := String.length

private def row : Caption String := ⟨0,"Wait",Window.mk 10 16⟩
private def flash : LightLayer := {slot := Window.mk 12 14, shade := 1}
private def style : Caption.LayerStyle :=
  {shade := 1,scene := 0,minimum := 9/2,background := [flash]}
private def strict := {style with minimumRun := 4}
private def spans (ws : List Window) := ws.map fun w => (w.start,w.stop)

#guard spans (style.runs row) == [(10,12),(14,16)]
#guard panel.checkLayers (fun _ => style) [row] 4
#guard !panel.checkLayers (fun _ => style) [row] 3
#guard !panel.checkLayers (fun _ => strict) [row] 4
#guard !panel.checkLayers (fun _ => style) [row,{row with booking := 1}] 4
#guard (panel.layerIssues (fun _ => strict) [row,{row with booking := 1}]).map
  (fun (r,ws) => (r.booking,spans ws)) == [(0,[(10,12),(14,16)]),(1,[(10,12),(14,16)])]

private def schedule (linger : Nat) :=
  Caption.Panel.minimumWhere 0 linger [panel] (panel.layerRule (fun _ => strict)) [row] 8
#guard (schedule 1).isNone
#guard (schedule 2).any fun (width,rows) =>
  width == 4 && spans (rows.map (·.slot)) == [(10,18)] &&
    panel.checkLayers (fun _ => strict) rows width

-- Compare with direct composition and a search over every possible run start.
private def check (n : Nat) :=
  let bg := {flash with slot := Window.mk 9 15,fade := ⟨n%4,n/4%4⟩}
  let s := {style with background := [bg],fade := ⟨n/16%4,n/64%4⟩}
  let y := LightLayer.composite [bg] 0
  let z := LightLayer.composite [bg,s.ink row] 0
  let ok := fun t => row.slot.active t && decide (s.minimum ≤ Contrast.ratio (z t) (y t))
  let ticks := List.range' 10 6
  let total := (ticks.filter ok).length
  let actual := s.runs row
  (List.range' 8 11).all (fun t => actual.any (·.active t) == ok t) &&
    (List.range 8).all fun k =>
      let continuous := ticks.any fun start => (List.range' start k).all ok
      ({s with minimumRun := k}).accepts row (n%7) == (decide (n%7 ≤ total) && continuous)

#guard (List.range 256).all check

private def late : LightLayer := {flash with slot := Window.mk 14 16}
private def early : LightLayer := {flash with slot := Window.mk 10 12}
#guard style.accepts row 4 && ({style with background := [late]}).accepts row 4
#guard !style.acceptsAll row [[late]] 4
#guard spans (style.sharedRuns row [[late],[late]]) == [(10,12)]
#guard (style.sharedRuns row [[late],[early]]).isEmpty
#guard style.acceptsAll row [] 4
#guard !strict.acceptsAll row [[late]] 2
#guard style.acceptsAll row [[late]] 2
private def sharedRule (r : Caption String) := style.acceptsAll r [[late]] (panel.ticks r.content)
#guard (Caption.Panel.retimeWhere 0 1 [panel] 4 sharedRule [row]).isNone
#guard (Caption.Panel.retimeWhere 0 2 [panel] 4 sharedRule [row]).any fun rows =>
  spans (rows.map (·.slot)) == [(10,18)]

private def plain := {style with background := []}
private def spot : Rect := ⟨7,4,1,1⟩
private def field : Caption.LayerArea :=
  ⟨plain,⟨2,3,10^12,10^12⟩,[(spot,flash),(⟨3,6,1,1⟩,late)]⟩

#guard field.firstFailure row 12 == some ((7,4),1)
#guard field.firstFailure row 13 == some ((7,4),1)
#guard field.firstFailure row 14 == some ((3,6),1)
#guard field.firstFailure row 11 == none
#guard spans (field.runs row) == [(10,12)]
#guard !field.accepts row 4
#guard field.accepts {row with slot := Window.mk 10 18} 4
#guard !({field with area := ⟨2,3,0,1⟩}).accepts row 0
#guard !({field with area := ⟨2,3,1,0⟩}).accepts row 0
#guard ({field with area := ⟨2,3,1,1⟩}).accepts row 6
-- An opaque patch can hide a failure in the underlying uniform stack.
#guard (Caption.LayerArea.mk style spot [(spot,{flash with shade := 0})]).accepts row 6

private def checkArea (n : Nat) :=
  let x := n%5
  let y := n/5%5
  let patch : Rect := ⟨x,y,n/25%3,n/75%3⟩
  let white := (patch,flash)
  let dark : Rect × LightLayer := (⟨2,1,2,2⟩,{flash with shade := 0})
  let effects := if n < 225 then [white,dark] else [dark,white]
  let a : Caption.LayerArea := ⟨plain,⟨1,1,3,3⟩,effects⟩
  let runs := a.runs row
  (List.range' 10 6).all fun t =>
    let bad := a.area.points.findSome? fun p =>
      let bg := (effects.filter fun e => e.1.contains p).map Prod.snd
      let ratio := Contrast.ratio 1 (LightLayer.composite bg 0 t)
      if ratio < 9/2 then some (p,ratio) else none
    a.firstFailure row t == bad && runs.any (·.active t) == bad.isNone

#guard (List.range 450).all checkArea

private def box : Caption.LayerArea := ⟨plain,⟨0,0,3,2⟩,[(⟨1,0,1,2⟩,flash)]⟩
private def stem (x : Nat) : Caption.InkPatch := {rect := ⟨x,0,1,2⟩}
private def mask : Caption.GlyphMask := ⟨box,[stem 0,stem 2]⟩
#guard !box.accepts row 6
#guard mask.accepts row 6
#guard mask.failures row 12 == some []
#guard ({mask with patches := [stem 1]}).failures row 12 == some [((1,0),1)]
#guard ({mask with patches := []}).failures row 12 == none
#guard !({mask with patches := []}).accepts row 0
#guard !({mask with patches := [stem 3]}).valid
#guard !({mask with patches := [stem 0,stem 0]}).valid
#guard !({mask with patches := [{rect := ⟨0,0,0,1⟩}]}).valid
#guard ({mask with patches := [stem 0,stem 1]}).valid
private def edge : Caption.InkPatch := {rect := ⟨0,0,1,2⟩,coverage := 7/40}
private def faint : Caption.InkPatch := {rect := ⟨2,0,1,2⟩,coverage := 1/8}
#guard ({mask with patches := [edge]}).accepts row 6
#guard ({mask with patches := [edge,faint]}).failures row 10 == some [((2,0),7/2)]

-- Compare runs against direct blending at every covered pixel and tick.
private def checkMask (n : Nat) :=
  let s := {plain with
    opacity := 3/4, opacityValid := by decide +kernel,
    fade := ⟨n%4,n/4%4⟩,minimumRun := n/16%7}
  let f := {box with style := s,effects := [(⟨n/112%3,1,1,1⟩,flash)]}
  let m : Caption.GlyphMask := ⟨f,[stem 0,{rect := ⟨2,0,1,2⟩,coverage := 1/2}]⟩
  let ticks := List.range' 10 6
  let ok := fun t => row.slot.active t && m.patches.all fun p => p.rect.points.all fun pt =>
    let bg := LightLayer.composite (f.stack pt) 0 t
    let alpha := s.fade.gain row.slot t * (3/4) * p.coverage
    decide (9/2 ≤ Contrast.ratio (Contrast.blend 1 alpha bg) bg)
  let total := (ticks.filter ok).length
  let continuous := ticks.any fun start => (List.range' start s.minimumRun).all ok
  let intervals := m.runs row
  m.accepts row 3 == (decide (3 ≤ total) && continuous) &&
    ticks.all fun t => intervals.any (·.active t) == ok t && (m.failures row t == some []) == ok t

#guard (List.range 336).all checkMask

-- Unordered or staggered rectangles still use the general overlap check.
private def stagger : List Caption.InkPatch :=
  [{rect := ⟨0,0,1,2⟩},{rect := ⟨1,0,1,1⟩},{rect := ⟨1,1,1,1⟩}]
#guard !Caption.GlyphMask.ordered stagger
#guard (Caption.GlyphMask.mk box stagger).valid
#guard (Caption.GlyphMask.mk box stagger.reverse).valid
#guard !(Caption.GlyphMask.mk box (stagger ++ [stem 0])).valid

private def patch (i : Nat) : Caption.InkPatch := {rect := ⟨i%3,i/3%2,1+i/6%2,1+i/12%2⟩}
private def compareValid (n : Nat) :=
  let m : Caption.GlyphMask := ⟨box,[patch n,patch (n/24),patch (n/576)]⟩
  let pts := m.patches.flatMap (·.rect.points)
  m.valid == (pts.all box.area.contains && pts.length == pts.eraseDups.length)

#guard (List.range (24^3)).all compareValid

end GamelibTest.CaptionLayers
