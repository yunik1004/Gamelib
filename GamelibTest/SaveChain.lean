import Gamelib.Verification.Save.Chain

namespace GamelibTest.SaveChain
open Gamelib

private def game : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s a => some ⟨s+a,[a]⟩⟩

-- Insert a marker before each input and each signal in both upgrades.
private def upgrade : Migration Nat Nat Nat Nat Nat Nat :=
  ⟨some,fun n => [0,n],fun n => [0,n],(· == ·)⟩

private theorem compatible : upgrade.Compatible game game := by
  intro s _
  refine ⟨s,rfl,by simp [upgrade],?_⟩
  intro a out step
  simp [game] at step
  subst out
  exact ⟨s+a,rfl,by simp [game,upgrade,System.runFrom]⟩

private def raw : SaveCodec Nat Nat := ⟨id,some⟩
private def four : SaveCodec Nat Nat := ⟨id,fun n => if n = 4 then some n else none⟩
private def parity : SaveCodec Nat Nat := ⟨(· % 2),some⟩
private def tagged : SaveCodec Nat (Bool × Nat) :=
  ⟨fun n => (true,n),fun (ok,n) => if ok then some n else none⟩
private def direct := upgrade.thenUpgrade upgrade
private def staged (middle : SaveCodec Nat Nat) (n : Nat) :=
  (upgrade.convertSave raw middle n).bind (upgrade.convertSave middle tagged)

#guard direct.convertSave raw tagged 4 == some (true,4)
#guard staged four 4 == some (true,4)
#guard direct.convertSave raw tagged 5 == some (true,5)
#guard staged four 5 == none
#guard staged parity 5 == some (true,1)
#guard direct.convertSave four tagged 5 == none
#guard direct.convertSave raw tagged 0 == staged parity 0

private def failsOnFive := {upgrade with load := fun n => if n = 5 then none else some n}
#guard (failsOnFive.thenUpgrade upgrade).convertSave raw tagged 5 == none
#guard (upgrade.thenUpgrade failsOnFive).convertSave raw tagged 5 == none

example : direct.convertSave raw tagged 4 = staged four 4 := by
  apply upgrade.convertSave_chain upgrade raw four tagged
  simp [raw,four,upgrade]

example {path : List Nat} {out : Change Nat Nat} (run : game.runFrom 4 path = some out) :
    ∃ data t final, staged four 4 = some data ∧ tagged.decode data = some t ∧
      game.runFrom t ((path.flatMap upgrade.action).flatMap upgrade.action) =
        some ⟨final,(out.signals.flatMap upgrade.event).flatMap upgrade.event⟩ := by
  have reach : game.Reachable 4 := (game.reachable_iff_replay 4).mpr ⟨[4],[4],rfl⟩
  obtain ⟨mid,data,t,final,left,right,_,decoded,_,replay,_⟩ :=
    upgrade.resume_converted_chain upgrade raw four tagged game game game compatible compatible
      rfl reach rfl (by simp [four,upgrade]) (fun _ _ => rfl) run
  exact ⟨data,t,final,Option.bind_eq_some_iff.mpr ⟨mid,left,right⟩,decoded,replay⟩

#guard (game.runFrom 4 ([2,3].flatMap direct.action)).any fun out =>
  out.state == 9 && out.signals == [0,0,0,2,0,0,0,3]

end GamelibTest.SaveChain
