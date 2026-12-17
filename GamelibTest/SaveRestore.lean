import Gamelib.Verification.Save.Restore

namespace GamelibTest.SaveRestore
open Gamelib

private def restore : SaveCodec (Nat × Bool) Nat :=
  ⟨fun s => s.1,fun d => if d = 0 then none else some (d % 10,false)⟩

private def lost (s t : Nat × Bool) : Option Nat :=
  if t.1 < s.1 then some (s.1 - t.1) else none

#guard restore.checkRestore lost (0,true) == some (.unreadable 0)
#guard restore.checkRestore lost (9,true) == none
#guard restore.checkRestore lost (10,false) == some (.rejected 10 (0,false) 10)
#guard restore.checkRestore lost (23,true) == some (.rejected 23 (3,false) 20)
#guard restore.checkRestore SaveCodec.checkExact (9,true) == some (.rejected 9 (9,false) ())
#guard restore.checkRestore SaveCodec.checkExact (9,false) == none
#guard restore.checkRestore SaveCodec.checkExact (0,true) == some (.unreadable 0)
#guard restore.checkRestore (fun _ _ => some "blocked") (9,false) ==
  some (.rejected 9 (9,false) "blocked")

-- The save omits a computed lookup function. Only progress must survive reload.
private structure State where
  progress : Nat
  lookup : Nat → Nat

private def progress : SaveCodec State Nat := ⟨State.progress,fun n => some ⟨n,id⟩⟩
private def compareProgress (s t : State) : Option Nat :=
  if s.progress = t.progress then none else some t.progress

#guard (progress.checkRestore compareProgress ⟨3,fun _ => 42⟩).isNone

private def game : Gamelib.System State Unit Unit :=
  ⟨⟨0,fun _ => 42⟩,fun s _ => some ⟨{s with progress := s.progress+1},[]⟩⟩

example : progress.Restores game (fun _ => true) compareProgress := by
  intro s _ _
  exact (progress.checkRestore_eq_none_iff compareProgress s).mpr
    ⟨⟨s.progress,id⟩,rfl,by simp [compareProgress]⟩

example : ¬progress.Lossless game (fun _ => true) := by
  intro h
  have eq := Option.some.inj (h game.initial .start rfl :
    some (State.mk 0 id) = some game.initial)
  have impossible := congrArg (fun s => s.lookup 0) eq
  exact Nat.noConfusion (show 0 = 42 from impossible)

end GamelibTest.SaveRestore
