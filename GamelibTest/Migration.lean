import Gamelib.Verification.Migration

namespace GamelibTest.Migration
open Gamelib

private def legacy : Gamelib.System Bool Bool Bool where
  initial := false
  step s a := if s == a then none else some ⟨a,[a]⟩

-- The intermediate state is transient. Only the completed sequence must agree.
private def current : Gamelib.System Nat Nat String where
  initial := 0
  step s a := match s,a with
    | 0,1 => some ⟨2,["begin"]⟩
    | 2,2 => some ⟨1,["done"]⟩
    | 1,0 => some ⟨0,[]⟩
    | _,_ => none

private def upgrade : Migration Bool Bool Bool Nat Nat String where
  load s := some s.toNat
  action a := if a then [1,2] else [0]
  event e := if e then ["begin","done"] else []
  preserves s t := s.toNat == t

private def probe (m : Migration Bool Bool Bool Nat Nat String) (game : Gamelib.System Nat Nat String) :=
  m.diagnose legacy game [true,false] false

#guard probe upgrade current == none
#guard probe {upgrade with load := fun _ => none} current == some .unreadable
#guard probe {upgrade with load := fun _ => some 1} current == some (.progress 1)
#guard probe {upgrade with load := fun s => if s then none else some 0} current ==
  some (.unreadableAfter true)
#guard probe {upgrade with action := fun _ => [1,0]} current == some (.rejected true)
#guard probe {upgrade with action := fun _ => [1]} current == some (.state true 1 2)
#guard probe {upgrade with event := fun _ => ["done","begin"]} current ==
  some (.signals true ["done","begin"] ["begin","done"])
#guard upgrade.findFailure legacy current [true,false] 1 == .unreachable

private def broken : Gamelib.System Nat Nat String :=
  {current with step := fun s a => if s == 1 then none else current.step s a}
#guard upgrade.findFailure legacy broken [true,false] 0 == .cutoff
#guard upgrade.findFailure legacy broken [true,false] 1 == .found [true]
#guard upgrade.findFailure legacy broken [true] 1 == .unreachable
#guard upgrade.diagnose legacy broken [true,false] true == some (.rejected false)
#guard {upgrade with action := fun _ => []}.findFailure legacy current [true] 0 == .found []

private theorem safe : upgrade.Compatible legacy current := by
  apply upgrade.compatible_of_unreachable legacy current (actions := [true,false]) (limit := 1)
  · native_decide
  · intro _ _ a _ _
    cases a <;> simp

example {s : Bool} (reach : legacy.Reachable s) {path : List Bool} {out : Change Bool Bool}
    (hit : legacy.runFrom s path = some out) :
    current.runFrom s.toNat (path.flatMap upgrade.action) =
      some ⟨out.state.toNat,out.signals.flatMap upgrade.event⟩ := by
  obtain ⟨t,eq,_,run⟩ := upgrade.resume legacy current safe reach
    (loaded := s.toNat) rfl hit
  change some out.state.toNat = some t at eq
  cases eq
  exact run

private def renameEvents : Migration Nat Nat String Nat Nat Nat where
  load := some
  action a := [a]
  event e := [e.length]
  preserves := (· == ·)

private def latest : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s a => (current.step s a).map fun out => ⟨out.state,out.signals.map String.length⟩⟩

#guard (upgrade.thenUpgrade renameEvents).action true == [1,2]
#guard (upgrade.thenUpgrade renameEvents).event true == [5,4]
#guard (upgrade.thenUpgrade renameEvents).findFailure legacy latest [false,true] 1 == .unreachable

example : (upgrade.thenUpgrade renameEvents).Compatible legacy latest := by
  apply upgrade.compatible_chain_initial legacy current renameEvents latest safe _ rfl
  intro s _
  refine ⟨s,rfl,by simp [renameEvents],?_⟩
  intro a out step
  refine ⟨out.state,rfl,?_⟩
  simp [latest,renameEvents,System.runFrom,step]
  induction out.signals <;> simp_all

-- Independently compare all enabled edges of the two reachable source states.
private def machine (code : Nat) : Gamelib.System Bool Bool Unit where
  initial := false
  step s a :=
    match code / 3 ^ (2 * s.toNat + a.toNat) % 3 with
    | 0 => none
    | n => some ⟨n == 2,[]⟩

private def identity : Migration Bool Bool Unit Bool Bool Unit :=
  ⟨some,fun a => [a],fun e => [e],(· == ·)⟩

private def agrees (i j : Nat) : Bool :=
  let old := machine i
  let next := machine j
  let bad := fun s => [false,true].any fun a =>
    match old.step s a with
    | none => false
    | some c => (next.step s a).map Change.state != some c.state
  let enter := [false,true].find? fun a => (old.step false a).any Change.state
  let expected := if bad false then RouteResult.found []
    else match enter with
      | some a => if bad true then .found [a] else .unreachable
      | none => .unreachable
  identity.findFailure old next [false,true] 1 == expected

example : ((List.range 81).all fun i => (List.range 81).all (agrees i)) = true := by native_decide

end GamelibTest.Migration
