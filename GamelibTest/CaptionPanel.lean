import Gamelib.Presentation.CaptionPanel

namespace GamelibTest.CaptionPanel
open Gamelib

private def panel : Caption.Panel Nat Unit where
  limit := 3
  tokens n := List.replicate n ()
  measure := List.length

private def first : Caption Nat := ⟨3,4,⟨0,5,by decide⟩⟩
private def second : Caption Nat := ⟨1,3,⟨3,6,by decide⟩⟩
private def rows := [first,second]

#guard panel.minimumWidth rows 1000000000 == some 3
#guard panel.minimumWidth rows 2 == none
#guard panel.minimumWidth [first] 2 == some 2
#guard panel.minimumWidth [second] 1 == some 1
#guard panel.minimumWidth [first,first] 4 == some 4
#guard panel.minimumWidth [] 0 == some 0
#guard panel.minimumWidth [{first with content := 0}] 0 == some 0
#guard (panel.unwrappable rows 0).map (·.booking) == [3,1]
#guard (panel.crowded rows 2).map (fun (w,es) =>
    (w.start,w.stop,es.map (·.row.booking))) == [(3,5,[3,1])]
#guard (panel.crowded rows 3).isEmpty
#guard panel.minimumWidth [first,{second with slot := ⟨5,9,by decide⟩}] 4 == some 2

private def slow := {panel with ticks := fun n => n + 1}
#guard (slow.tooBrief rows).map (·.booking) == [1]
#guard (Caption.readingShortfalls slow.ticks [second,first,second]).map
  (fun (r,n) => (r.booking,n)) == [(1,1),(1,1)]
#guard (Caption.readingShortfalls slow.ticks [first]).isEmpty
#guard (first.map Nat.succ).content == 5
#guard (first.map Nat.succ).booking == 3
#guard (first.map Nat.succ).slot.active 4
#guard !(first.map Nat.succ).slot.active 5
#guard slow.minimumWidth rows 100 == none
#guard slow.check [first] 2

private def pairs := {panel with allowed := fun line => line.length == 2}
#guard (pairs.unwrappable rows 4).map (·.booking) == [1]
#guard pairs.minimumWidth rows 100 == none
#guard !({panel with limit := 0} : Caption.Panel Nat Unit).check rows 100

-- A unit-width font gives an independent line-count formula.
private def compareWidths :=
  (List.range 5).all fun a => (List.range 5).all fun b =>
  (List.range 5).all fun limit => [true,false].all fun overlap =>
    let x := {first with content := a}
    let y := {second with content := b, slot := if overlap then second.slot else ⟨5,9,by decide⟩}
    let expected := (List.range 5).find? fun w =>
      if w == 0 then a == 0 && b == 0
      else
        let left := (a + w - 1) / w
        let right := (b + w - 1) / w
        (if overlap then left + right else max left right) ≤ limit
    ({panel with limit} : Caption.Panel Nat Unit).minimumWidth [x,y] 4 == expected

#guard compareWidths

#guard Caption.Panel.demand (List.replicate 100000 ⟨0,(),⟨0,2,by decide⟩⟩)
  (fun _ => [[1],[2]]) 0 == 200000

end GamelibTest.CaptionPanel
