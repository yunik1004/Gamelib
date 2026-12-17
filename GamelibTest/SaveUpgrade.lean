import Gamelib.Verification.Save.Upgrade
import Gamelib.Verification.Reachability.Issues
import Gamelib.Simulation.StateAudit

namespace GamelibTest.SaveUpgrade
open Gamelib

private def game : Gamelib.System Nat Bool Nat :=
  ⟨0,fun s advance => if advance then some ⟨s+1,[s]⟩ else some ⟨0,[]⟩⟩
private def upgrade : Migration Nat Bool Nat Nat Bool Nat :=
  ⟨some,fun a => [a],fun e => [e],(· == ·)⟩
private def exactSave : SaveCodec Nat Nat := ⟨id,some⟩
private def capped : SaveCodec Nat Nat := ⟨(· % 3),some⟩
private def rejects : SaveCodec Nat Nat := ⟨id,fun n => if n < 3 then some n else none⟩
private def limit := upgrade.checkpointIssue? exactSave capped

#guard upgrade.checkpointIssue? capped rejects 3 == some (.source (.changed 0 0))
#guard upgrade.checkpointIssue? rejects capped 3 == some (.source (.unreadable 3))
#guard upgrade.checkpointIssue? exactSave rejects 3 == some (.conversion (.unreadableTarget 3))
#guard limit 3 == some (.conversion (.changedTarget 0 3 0))
#guard (game.findStateIssue limit [false,true] 2).route == .cutoff
#guard game.findStateIssue limit [false,true] 3 ==
  .found [true,true,true] 3 (.conversion (.changedTarget 0 3 0))
#guard game.firstStateIssue? limit [true,false,true,true,true,false] ==
  some (.after 4 true 3 (.conversion (.changedTarget 0 3 0)))

-- Reading a lossy source record alone cannot expose the lost progress.
#guard match upgrade.checkedConvert capped exactSave (capped.encode 3) with
  | .ok data => data == 0
  | .error _ => false

private theorem compatible : upgrade.Compatible game game := by
  intro s _
  refine ⟨s,rfl,by simp [upgrade],?_⟩
  intro a out step
  refine ⟨out.state,rfl,?_⟩
  simp [upgrade,System.runFrom,step]

example {path : List Bool} {out : Change Nat Nat}
    (run : game.runFrom 2 path = some out) :
    ∃ data t final, upgrade.checkedConvert exactSave capped 2 = .ok data ∧
      capped.decode data = some t ∧
      game.runFrom t (path.flatMap upgrade.action) = some ⟨final,out.signals.flatMap upgrade.event⟩ := by
  have reach : game.Reachable 2 := (game.reachable_iff_replay 2).mpr ⟨[true,true],[0,1],rfl⟩
  obtain ⟨data,t,last,ok,read,_,continuation,_⟩ :=
    upgrade.resume_checked exactSave capped game game compatible reach rfl run
  exact ⟨data,t,last,ok,read,continuation⟩

-- Enumerate every partial function from two states to two states.
private def partialMap (n : Nat) (b : Bool) : Option Bool :=
  match (if b then n / 3 else n) % 3 with
  | 0 => none
  | 1 => some false
  | _ => some true

private def format (n : Nat) : SaveCodec Bool Bool :=
  ⟨fun b => n.testBit b.toNat,partialMap (n / 4)⟩

-- Read both records directly to determine the first failed stage.
private def expected (m : Migration Bool Unit Unit Bool Unit Unit)
    (src dst : SaveCodec Bool Bool) (s : Bool) :
    Option (Migration.CheckpointIssue Bool Bool Bool Bool) := do
  let old := src.encode s
  let some read := src.decode old | return .source (.unreadable old)
  if read != s then return .source (.changed old read)
  let some loaded := m.load read | return .conversion (.unsupported read)
  if !m.preserves read loaded then return .conversion (.progress read loaded)
  let data := dst.encode loaded
  let some actual := dst.decode data | return .conversion (.unreadableTarget data)
  if actual != loaded then return .conversion (.changedTarget data loaded actual)
  none

-- Two states, 36 formats per side, nine load functions and 16 progress relations.
#guard (List.range 36).all fun i => (List.range 36).all fun j =>
  (List.range 9).all fun load => (List.range 16).all fun mask =>
    let m : Migration Bool Unit Unit Bool Unit Unit :=
      ⟨partialMap load,fun _ => [],fun _ => [],fun a b => mask.testBit (2*a.toNat+b.toNat)⟩
    [false,true].all fun s =>
      m.checkpointIssue? (format i) (format j) s == expected m (format i) (format j) s

end GamelibTest.SaveUpgrade
