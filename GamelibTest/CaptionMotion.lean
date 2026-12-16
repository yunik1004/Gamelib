import Gamelib.Presentation.CaptionMotion

namespace GamelibTest.CaptionMotion
open Gamelib Gamelib.Caption

private def row : Caption String := ⟨0,"Wait",Window.mk 10 20⟩
private def light : LightLayer := {slot := Window.mk 0 30,shade := 1}
private def frame (x : Nat) (fade : Fade := {}) : GlyphMask :=
  { field := {
      area := ⟨0,0,4,1⟩
      style := {shade := 1,scene := 0,minimum := 6,fade}
      effects := [(⟨x,0,1,1⟩,light)] }
    patches := [{rect := ⟨1,0,1,1⟩}] }
private def clear := frame 0
private def blocked := frame 1
private def bad := {clear with patches := []}
private def track : Motion :=
  ⟨bad,[⟨16,clear⟩,⟨9,clear⟩,⟨14,bad⟩,⟨14,blocked⟩,⟨11,frame 2⟩,⟨20,bad⟩],4⟩
private def edges (ws : List Window) := ws.map fun w => (w.start,w.stop)

#guard edges (track.runs row) == [(10,14),(16,20)]
#guard track.firstInvalid row == none
#guard track.firstMiss row == some 14
#guard (track.frame 14).failures row 14 == some [((1,0),1)]
#guard track.accepts row 8
#guard !track.accepts row 9
#guard !({track with minimumRun := 5}).accepts row 8
private def broken := {track with changes := track.changes ++ [Timed.mk 14 bad]}
#guard broken.firstInvalid row == some 14
#guard !broken.accepts row 0

-- The original eight-tick rise reaches a ratio of six at tick 12.
private def ramp : Motion := ⟨frame 0 ⟨8,0⟩,[⟨11,frame 2 ⟨8,0⟩⟩,⟨15,frame 3 ⟨8,0⟩⟩],0⟩
#guard edges (ramp.runs row) == [(12,20)]
#guard ramp.firstMiss row == some 10
#guard (Motion.mk clear [] 0).firstMiss row == none

private def check (n : Nat) :=
  let m : Motion := ⟨clear,[⟨9+n%12,blocked⟩,⟨9+n/12%12,clear⟩,⟨9+n/144%3,frame 3⟩],n%5⟩
  let ticks := List.range' 10 10
  let ok := fun t => row.slot.active t && (m.frame t).failures row t == some []
  let runs := m.runs row
  let continuous := ticks.any fun t => (List.range' t m.minimumRun).all ok
  ticks.all (fun t => runs.any (·.active t) == ok t) &&
    m.firstMiss row == ticks.find? (fun t => !ok t) &&
    m.accepts row 5 == (decide (5 ≤ (ticks.filter ok).length) && continuous)

#guard (List.range 432).all check

private def path : PixelSlide := ⟨Window.mk 10 19,(0,0),(3,0)⟩
private def sweep := Motion.slide path (fun p => frame p.1) 4
#guard sweep.firstMiss row == some 13
#guard edges (sweep.runs row) == [(10,13),(16,20)]
#guard sweep.accepts row 7
#guard !sweep.accepts row 8

private def returnPath : PixelPath where
  first := ⟨10,(0,0)⟩
  rest := [⟨14,(2,0)⟩,⟨16,(2,0)⟩,⟨20,(0,0)⟩]
private def moving := Motion.follow returnPath (fun p => frame p.1) 4
#guard moving.firstMiss row == some 12
#guard edges (moving.runs row) == [(10,12),(14,18)]
#guard moving.accepts row 6
#guard !moving.accepts row 7

private def both (glyph effect : Point2) : Caption.GlyphMask :=
  {frame effect.1 with patches := [{rect := ⟨glyph.1,0,1,1⟩}]}
private def forward : PixelPath where
  first := ⟨10,(0,0)⟩
  rest := [⟨14,(2,0)⟩]
private def backward : PixelPath where
  first := ⟨10,(2,0)⟩
  rest := [⟨16,(0,0)⟩]
private def cross := Motion.followPair forward backward both
#guard cross.changes.map (·.atTime) == [12,13,14,16]
#guard cross.firstMiss row == some 13
#guard edges (cross.runs row) == [(10,13),(14,20)]
-- Swapping pixels on one tick must never produce an intermediate collision.
private def swap := Motion.followPair
  {first := ⟨10,(0,0)⟩,rest := [⟨12,(1,0)⟩]}
  {first := ⟨10,(1,0)⟩,rest := [⟨12,(0,0)⟩]} both
#guard swap.changes.map (·.atTime) == [12]
#guard swap.firstMiss row == none
#guard swap.accepts row 10

private def bare := {clear with field := {clear.field with effects := []}}
private def patch (lamp : LightLayer) (p : Point2) : Rect × LightLayer :=
  (⟨p.1,p.2,1,1⟩,lamp)
private def white := patch light
private def black := patch {light with shade := 0}
private def cover := Motion.movingEffects bare
  [(forward,white),(returnPath,white),(backward,black)]
private def expose := Motion.movingEffects bare
  [(backward,black),(forward,white),(returnPath,white)]
#guard cover.changes.map (·.atTime) == [12,13,14,16,18,20]
#guard edges (cover.runs row) == [(10,12),(13,18)]
#guard edges (expose.runs row) == [(10,12),(14,18)]
#guard cover.accepts row 7
#guard !expose.accepts row 7
#guard (Motion.movingEffects blocked []).firstMiss row == some 10

end GamelibTest.CaptionMotion
