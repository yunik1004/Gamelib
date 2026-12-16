import Gamelib.Presentation.CaptionAlpha

namespace GamelibTest.CaptionAlpha
open Gamelib Gamelib.Caption

private def box : LayerArea where
  area := ⟨17,23,3,2⟩
  style := {shade := 1, scene := 0, minimum := 9/2}
  effects := []

private def decode := GlyphMask.fromAlpha box
#guard (decode []).isNone
#guard (decode [[255,255,255]]).isNone
#guard (decode [[1,2,3],[4,5]]).isNone
#guard (decode [[1,2,3,4],[4,5]]).isNone
#guard (decode [[0,0,0],[0,0,0]]).isNone
#guard (decode [[0,255,255],[255,255,0]]).any fun m =>
  m.patches.map (·.rect) == [⟨18,23,2,1⟩,⟨17,24,2,1⟩]
#guard (decode [[128,128,0],[0,1,255]]).any fun m =>
  m.pixels == [((17,23),128/255),((18,23),128/255),((18,24),1/255),((19,24),1)]
private def row : Caption String := ⟨0,"I",Window.mk 0 10⟩
#guard (decode [[0,44,0],[0,44,0]]).any fun m => !m.accepts row 1
#guard (decode [[0,45,0],[0,45,0]]).any fun m => m.accepts row 10

private def check (xs : List UInt8) :=
  let data := [xs.take 3,xs.drop 3]
  let expected := (box.area.points.zip xs).filterMap fun (p,v) =>
    if v == 0 then none else some (p,v.toNat / (255 : Rat))
  match decode data with
  | none => expected.isEmpty
  | some m => GlyphMask.ordered m.patches && m.valid && m.pixels == expected

#guard (List.range 256).all fun i => check (List.replicate 6 i.toUInt8)
#guard (List.range (4^6)).all fun n =>
  check ((List.range 6).map fun i => ((n / (4^i) % 4) * 85).toUInt8)

-- Every byte starts a new patch. The last patch rules out every tick.
private def wide : LayerArea := {box with area := ⟨17,23,20000,1⟩}
private def line := (List.range 20000).map fun i => if i%2 == 0 then (255 : UInt8) else 1
#guard (GlyphMask.fromAlpha wide [line]).any fun m =>
  m.patches.length == 20000 && GlyphMask.ordered m.patches && m.valid &&
    (m.runs row).isEmpty && !m.accepts row 1

end GamelibTest.CaptionAlpha
