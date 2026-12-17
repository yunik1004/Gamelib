import Gamelib.Verification.Save.Commands

namespace GamelibTest.SaveCommands
open Gamelib

-- A player may equip a badge only after earning it.
private structure State where
  earned : Bool
  equipped : Bool
  deriving DecidableEq

private inductive Action where
  | earn | equip

private def game : Gamelib.System State Action Nat :=
  ⟨⟨false,false⟩,fun s a => match a with
    | .earn => some ⟨{s with earned := true},[1]⟩
    | .equip => if s.earned then some ⟨{s with equipped := true},[2]⟩ else none⟩

private def valid (s : State) := s.equipped → s.earned
private def allow (_ : State) := true
private def codec : SaveCodec State Bool := ⟨State.earned,fun earned => some ⟨earned,false⟩⟩
private def broken : SaveCodec State Bool := ⟨State.earned,fun earned => some ⟨earned,true⟩⟩
private def unreadable : SaveCodec State Bool := ⟨State.earned,fun _ => none⟩

example {s : State} (reach : (codec.withReload game allow).Reachable s) : valid s := by
  refine codec.withReload_invariant game allow valid (by simp [game,valid]) ?_ ?_ reach
  · intro t a c _ step
    cases a with
    | earn => simp [game] at step; subst c; simp [valid]
    | equip =>
      cases h : t.earned <;> simp [game,h] at step
      subst c
      simp [valid]
  · intro t u _ _ reload
    simp [codec] at reload
    subst u
    simp [valid]

private def path : List (SaveCodec.Command Action) := [.input .earn,.input .equip,.reload,.reload]

#guard (codec.withReload game allow).replay path |>.any fun c =>
  c.state == ⟨true,false⟩ && c.signals == [1,2]
#guard (SaveCodec.reference game allow).replay path |>.any fun c =>
  c.state == ⟨true,true⟩ && c.signals == [1,2]
#guard ((codec.withReload game allow).replay [.input .equip]).isNone
#guard ((unreadable.withReload game allow).replay [.reload]).isNone
#guard ((broken.withReload game State.earned).replay [.reload]).isNone

example : ∃ s, (broken.withReload game allow).Reachable s ∧ ¬valid s := by
  refine ⟨⟨false,true⟩,?_,by simp [valid]⟩
  exact ((broken.withReload game allow).reachable_iff_replay _).mpr ⟨[.reload],[],rfl⟩

end GamelibTest.SaveCommands
