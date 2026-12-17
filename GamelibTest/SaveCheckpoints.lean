import Gamelib.Verification.Save.Checkpoints
import Gamelib.Verification.Save.Commands

namespace GamelibTest.SaveCheckpoints
open Gamelib

private def game : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a => if a ≤ 2 then some ⟨s+a,[]⟩ else none⟩
private def store : SaveCodec Nat Nat :=
  ⟨id,fun n => if n = 2 then none else some (n % 4)⟩
private def enabled (s : Nat) := s != 2
private def inspect := store.firstRestoreIssue? game enabled SaveCodec.checkExact

#guard inspect [] == none
#guard inspect [2,1] == none
#guard inspect [1,1,2,5] == some (.after 2 2 4 (.rejected 4 0 ()))
#guard inspect [1,1,5,2] == some (.rejected 2 2 5)
#guard store.firstRestoreIssue? game (fun _ => true) SaveCodec.checkExact [1,1,2] ==
  some (.after 1 1 2 (.unreadable 2))
#guard store.firstRestoreIssue? {game with initial := 2} (fun _ => true) SaveCodec.checkExact [] ==
  some (.initial 2 (.unreadable 2))

-- Probing the decoder leaves subsequent actions on the original state.
private def bump : SaveCodec Nat Nat := ⟨id,fun n => some (n+1)⟩
private def small (_ t : Nat) : Option Nat := if t ≤ 2 then none else some t
#guard bump.firstRestoreIssue? game (fun _ => true) small [1] == none
#guard bump.firstRestoreIssue? game (fun _ => true) small [1,1] ==
  some (.after 1 1 2 (.rejected 2 3 3))
#guard (bump.withReload game (fun _ => true)).endpoint 0 [.reload,.input 1,.reload] == some 3

private def reference (path : List Nat) :=
  path.zipIdx.findSome? fun (a,i) => do
    let before ← game.endpoint 0 (path.take i)
    match game.step before a with
    | none => some (System.StateIssue.rejected i before a)
    | some c =>
      if enabled c.state then
        (store.checkRestore SaveCodec.checkExact c.state).map (.after i a c.state ·)
      else none

private def paths : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let tails := paths n
    (List.range 4).flatMap fun a => tails.map (a :: ·)

#guard ((List.range 7).flatMap paths).all fun path => inspect path == reference path

example {S D A E : Type} [DecidableEq S] (codec : SaveCodec S D)
    (g : Gamelib.System S A E) (canSave : S → Bool) :
    codec.Lossless g canSave ↔ ∀ path out, g.replay path = some out →
      codec.firstRestoreIssue? g canSave SaveCodec.checkExact path = none := by
  rw [← codec.restores_exact_iff,codec.restores_iff_firstRestoreIssue]

end GamelibTest.SaveCheckpoints
