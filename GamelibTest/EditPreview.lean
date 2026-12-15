import Gamelib.Interaction.EditPreview

namespace GamelibTest.EditPreview
open Gamelib EditSession.Preview

private def menu : EditSession Nat Unit Nat where
  edit := fun _ _ n => some n
  valid := fun n => n ≤ 10

private def start : List (Action Unit Nat) := [.editor (.change 8), .editor .apply]
private def run (path : List (Action Unit Nat)) (ticks := 5) :=
  (system menu ticks 3 () 7).replay path

#guard (run start 0).isNone
#guard (run [.editor .apply]).isNone
#guard (run [.editor (.change 11), .editor .apply]).isNone
#guard (run (start ++ [.editor .back])).isNone
#guard (run (start ++ [.editor .apply])).isNone
#guard (run (start ++ [.editor (.change 7)])).isNone
#guard (run (start ++ [.respond 5 .keep, .editor (.complete 8 true)])).isNone
#guard (run (start ++ [.respond 4 .keep, .editor (.complete 7 true)])).isNone

private def snapshot (tail : List (Action Unit Nat)) :=
  (run (start ++ tail)).map fun c =>
    (c.state.displayed,c.state.editor.saved,c.state.editor.draft,c.state.remaining,
      c.state.editor.ticket,c.signals)

#guard snapshot [] == some (8,3,8,5,7,[])
#guard snapshot [.respond 4 .wait] == some (8,3,8,1,7,[])
#guard snapshot [.respond 4 .cancel] == some (3,3,8,0,7,[])
#guard snapshot [.respond 5 .keep] == some (3,3,8,0,7,[])
#guard snapshot [.respond 6 .wait, .respond 0 .keep] == some (3,3,8,0,7,[])
#guard snapshot [.respond 4 .keep] == some (8,3,8,0,8,[.request 8 8])
#guard snapshot [.respond 4 .keep, .editor (.complete 8 false)] ==
  some (3,3,8,0,8,[.request 8 8,.failed 8])
#guard snapshot [.respond 4 .keep, .editor (.complete 8 false), .editor .apply,
    .respond 0 .keep, .editor (.complete 9 true)] ==
  some (8,8,8,0,9,[.request 8 8,.failed 8,.request 9 8,.committed 9 8])

-- Check the displayed value and the request independently of the countdown implementation.
private def check (duration a b : Nat) (d : Decision) : Bool :=
  match run (start ++ [.respond a .wait, .respond b d]) duration with
  | none => duration == 0
  | some c =>
    let live := a+b < duration
    let submit := live && d == .keep
    let shown := live && d != .cancel
    c.state.displayed == (if shown then 8 else 3) &&
    c.state.remaining == (if d == .wait then duration - (a+b) else 0) &&
    c.signals == (if submit then [.request 8 8] else []) &&
    menu.audit 3 c.signals 7 == some c.state.editor.record

#guard (List.range 10).all fun duration => (List.range 11).all fun a =>
  (List.range 11).all fun b => [Decision.wait,.cancel,.keep].all (check duration a b)

private def queue := Queued.system menu 5 3 () 20 40 100

private def reopen : List (Queued.Delivery Unit Nat) :=
  [⟨100,.editor (.change 8)⟩, ⟨100,.editor .apply⟩, ⟨102,.reply 41 .cancel⟩,
   ⟨102,.editor (.change 9)⟩, ⟨103,.editor .apply⟩]

private def receive (tail : List (Queued.Delivery Unit Nat)) :=
  (queue.replay (reopen ++ tail)).map fun c =>
    (c.state.dialog,c.state.preview.displayed,c.state.preview.remaining,c.signals)

#guard (queue.replay [⟨99,.tick⟩]).isNone
#guard (receive [⟨104,.tick⟩,⟨103,.reply 42 .keep⟩]).isNone
#guard receive [⟨104,.reply 41 .keep⟩,⟨104,.reply 43 .cancel⟩] == some (42,9,4,[])
#guard receive [⟨108,.reply 41 .keep⟩] == some (42,3,0,[])
#guard receive [⟨107,.reply 42 .keep⟩,⟨107,.reply 42 .keep⟩] == some (42,9,0,[.request 21 9])
#guard receive [⟨108,.editor .apply⟩,⟨108,.reply 42 .keep⟩] == some (43,9,5,[])
#guard receive [⟨104,.reply 42 .keep⟩,⟨105,.editor (.complete 21 false)⟩,
    ⟨106,.editor .apply⟩,⟨107,.reply 42 .cancel⟩,⟨108,.reply 43 .keep⟩] ==
  some (43,9,0,[.request 21 9,.failed 21,.request 22 9])

#guard (List.range 10).all fun dt => (List.range 5).all fun offset =>
  [Decision.wait,.keep,.cancel].all fun d =>
    let current := offset == 2
    let pending := current && d == .keep && dt < 5
    let active := dt < 5 && (!current || d == .wait)
    receive [⟨103+dt,.reply (40+offset) d⟩] ==
      some (42,if active || pending then 9 else 3,if active then 5-dt else 0,
        if pending then [.request 21 9] else [])

end GamelibTest.EditPreview
