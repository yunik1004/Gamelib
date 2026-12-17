import Gamelib.Time.Settings.Cursor

open Gamelib

private def changes : Timeline Nat Nat := [⟨2,1⟩,⟨0,7⟩,⟨1,5⟩,⟨0,0⟩]
private def start := Timed.Cursor.start 4 changes
private def first := start.advance 0

#guard start.value == 4
#guard first.1 == [⟨0,7⟩,⟨0,0⟩]
#guard first.2.value == 0
#guard first.2.advance 0 == ([],first.2)
#guard first.2.advance 1 == ([⟨1,5⟩],⟨5,[⟨2,1⟩]⟩)
#guard (first.2.advance 1).2.advance 0 == ([],(first.2.advance 1).2)
#guard (Timed.Cursor.start 4 []).advance 0 == ([],⟨4,[]⟩)

-- The raw queue blocks on a future record. Starting playback sorts the queue.
#guard (Timed.drain changes 0).1 == []
#guard (TimeOrder.Cursor.start Timed.atTime changes).latest? == none
#guard ((TimeOrder.Cursor.start Timed.atTime changes).advance Timed.atTime 0).1 == first.1

example {S : Type} (cur : Timed.Cursor S) (a b : Nat) :
    cur.advance (max a b) =
      ((cur.advance a).1 ++ ((cur.advance a).2.advance b).1,((cur.advance a).2.advance b).2) :=
  cur.advance_append a b

-- Include tick zero and visit every tie in source order, with no indexed lookups.
private def replay : Bool := Id.run do
  let xs := (List.range 100000).reverse.map fun n => Timed.mk (n / 2) n
  let mut pos := Timed.Cursor.start 0 xs
  for t in [0:50000] do
    let (due,next) := pos.advance t
    unless due == [⟨t,t*2+1⟩,⟨t,t*2⟩] && next.value == t*2 do return false
    let (idle,rest) := next.advance (t-1)
    unless idle.isEmpty && rest.value == next.value do return false
    pos := rest
  return pos.remaining.isEmpty

#guard replay
