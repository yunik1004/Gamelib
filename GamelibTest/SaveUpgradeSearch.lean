import Gamelib.Verification.Save.UpgradeSearch

namespace GamelibTest.SaveUpgradeSearch
open Gamelib

private def game : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s next => if next then
    if s < 3 then some ⟨s+1,[]⟩ else none
  else some ⟨0,[]⟩⟩
private def upgrade : Migration Nat Bool Unit Nat Bool Unit :=
  ⟨some,fun a => [a],fun e => [e],(· == ·)⟩
private def exactSave : SaveCodec Nat Nat := ⟨id,some⟩
private def broken : SaveCodec Nat Nat := ⟨id,fun _ => none⟩
private def capped : SaveCodec Nat Nat := ⟨(· % 2),some⟩
private def checkpoint (s : Nat) := s == 3
private def menu (s : Nat) := if s == 3 then [false] else [false,true]

#guard upgrade.findCheckpointIssue broken exactSave game (fun _ => true) [] 0 ==
  .found [] 0 (.source (.unreadable 0))
#guard upgrade.findCheckpointIssueBy exactSave capped game checkpoint menu 2 == .cutoff
#guard upgrade.findCheckpointIssueBy exactSave capped game checkpoint menu 3 ==
  .found [true,true,true] 3 (.conversion (.changedTarget 1 3 1))
#guard upgrade.findCheckpointIssue capped broken game checkpoint [false,true] 8 ==
  .found [true,true,true] 3 (.source (.changed 1 1))
#guard upgrade.findCheckpointIssue exactSave capped game (fun _ => true) [true,false] 8 ==
  .found [true,true] 2 (.conversion (.changedTarget 0 2 0))
#guard upgrade.findCheckpointIssue exactSave capped game checkpoint [false] 3 == .unreachable
#guard upgrade.findCheckpointIssue broken capped game (fun _ => false) [false,true] 3 == .unreachable

example : ∀ s, game.Reachable s → checkpoint s →
    upgrade.checkpointIssue? exactSave exactSave s = none := by
  apply upgrade.checkpoints_of_unreachableBy exactSave exactSave game checkpoint
    (choices := menu) (limit := 3)
  · native_decide
  · intro s _ a out step
    cases a <;> simp [game,menu] at step ⊢ <;> split <;> simp_all

example : ∀ s, game.Reachable s → checkpoint s →
    upgrade.checkpointIssue? exactSave exactSave s = none := by
  apply upgrade.checkpoints_of_unreachable exactSave exactSave game checkpoint
    (actions := [true,false]) (limit := 3)
  · native_decide
  · intro s _ a _ _
    cases a <;> simp

end GamelibTest.SaveUpgradeSearch
