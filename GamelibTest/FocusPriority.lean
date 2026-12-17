import Gamelib.Interaction.Focus.Indexed
import Gamelib.Interaction.Focus.Priority

namespace GamelibTest.FocusPriority
open Gamelib

private def rows (moves : Transitions Nat Nat) :=
  moves.map fun e => (e.source,e.action,e.target)

private def first : Transitions Nat Nat :=
  [⟨1,0,3⟩,⟨0,0,4⟩,⟨1,0,2⟩,⟨1,1,1⟩,⟨0,0,4⟩]
private def base : Transitions Nat Nat :=
  [⟨0,1,2⟩,⟨1,0,4⟩,⟨1,0,3⟩,⟨2,1,0⟩,⟨0,1,3⟩,⟨0,0,1⟩]

-- Only duplicates shadowed by a preferred pair disappear from the fallback.
#guard rows (Transitions.prioritize first base) ==
  [(1,0,3),(0,0,4),(1,1,1),(0,1,2),(2,1,0),(0,1,3)]
#guard !(Transitions.prioritize first base).deterministic
#guard (Transitions.prioritize first (base.take 4)).deterministic
#guard rows (Transitions.prioritize [] base) == rows base
#guard rows (Transitions.prioritize first []) == [(1,0,3),(0,0,4),(1,1,1)]
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  rows (Transitions.prioritizeIndexed first base) == rows (Transitions.prioritize first base)

-- Keep the first target across a long preference list and retain both fallback duplicates.
#guard
  let ids := List.range 6000
  let preferred : Transitions Nat Nat := ids.map fun i => ⟨i,0,i+1⟩
  let fallback : Transitions Nat Nat := [⟨0,0,2⟩,⟨0,1,7⟩,⟨5999,0,3⟩,⟨0,1,8⟩]
  rows (Transitions.prioritize (preferred ++ [⟨0,0,9⟩]) fallback) ==
    (ids.map fun i => (i,0,i+1)) ++ [(0,1,7),(0,1,8)]

private def tile (i : Nat) : Widget Nat Nat Unit Nat where
  id := i
  frame := ⟨4*i,0,4,4⟩
  enabled s := i != 1 || s.testBit 0
  visible s := i != 2 || s.testBit 1
  handle _ _ := some i

private def menu : Panel Nat Nat Unit Nat :=
  ⟨⟨0,0,20,4⟩,(List.range 5).map tile⟩

private def plan : FocusPlan Nat Nat Nat Nat where
  moves _ := [⟨0,0,0⟩,⟨0,2,1⟩,⟨0,2,4⟩,⟨0,3,4⟩]
  inScope s i := i != 3 || s.testBit 2
  activate _ i _ := some (i+10)
  restore _ _ _ _ := 4

private def preferred (s : Nat) : Transitions Nat Nat :=
  [⟨0,0,9⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨0,0,3⟩,⟨0,0,4⟩,
   ⟨0,1,1⟩,⟨0,2,2⟩,⟨0,3,3⟩,⟨0,4,0⟩,⟨1,4,0⟩,⟨2,4,0⟩,⟨3,4,0⟩,
   ⟨4,0,if s == 7 then 1 else 0⟩]

private def custom := menu.preferFocusMoves plan preferred
private def game : System Nat Nat Nat := ⟨0,fun _ a => some ⟨7,[a]⟩⟩

-- Every source and destination is live. Two unshadowed rows share key 2.
#guard
  let ids := List.range 100000
  let panel := {menu with viewport := ⟨0,0,400000,4⟩, widgets := ids.map tile}
  let moves : Transitions Nat Nat := ids.map fun i => ⟨i,0,i⟩
  let indexed := panel.preferFocusMovesIndexed plan (fun _ => moves ++ [⟨0,0,1⟩])
  let screen := panel.prepareFocus game indexed 7
  rows (indexed.moves 7) == (ids.map fun i => (i,0,i)) ++ [(0,2,1),(0,2,4),(0,3,4)] &&
    ids.all fun i =>
      screen.keyOutcome i 0 == .move i &&
        match screen.step i 0 with
        | .ok out => out.state == (7,i) && out.signals.isEmpty
        | .error _ => false

-- A long walk reuses the screen index until the first unbound key.
#guard
  let ids := List.range 10000
  let panel := {menu with viewport := ⟨0,0,40000,4⟩, widgets := ids.map tile}
  let cycle : FocusPlan Nat Nat Nat Nat :=
    { moves := fun _ => ids.map fun i => ⟨i,0,(i+1)%10000⟩
      activate := fun _ _ _ => none }
  match panel.replayFocusIndexed game cycle (7,12) (List.replicate 100000 0 ++ [3,0]) with
  | .error e => e.index == 100000 && e.key == 3 && e.before.state == (7,12) &&
      e.before.signals.isEmpty && e.issue == .unbound
  | .ok _ => false

private def actions : FocusPlan Nat Nat Nat Nat :=
  {plan with
    activate := fun _ _ k => if k == 5 then none else some k
    restore := fun _ _ _ _ => 1}

private def changeScreen : System Nat Nat Nat :=
  ⟨0,fun _ k => if k == 6 then none else some ⟨if k == 7 then 7 else 0,[k,1]⟩⟩

-- Key 7 silently changes screens and restores widget 4. The next movement
-- must use the new bindings even though the activation emitted no signals.
private def replayGame : System Nat Nat Nat :=
  ⟨0,fun s k => if k == 7 then some ⟨7,[]⟩ else
    if k > 7 then some ⟨s,[k,1]⟩ else changeScreen.step s k⟩

private def replayPlan : FocusPlan Nat Nat Nat Nat :=
  {actions with
    moves := fun s => ⟨4,0,if s == 7 then 1 else 0⟩ :: plan.moves s
    restore := fun _ _ _ s => if s == 7 then 4 else 1}

private def checkReplay (start : Nat × Nat) (keys : List Nat)
    (state : Nat × Nat) (signals : List Nat)
    (failure : Option (Nat × Nat × FocusIssue Nat) := none) : Bool :=
  letI : Hashable Nat := ⟨fun _ => 0⟩
  [menu.replayFocus replayGame replayPlan start keys,
   menu.replayFocusIndexed replayGame replayPlan start keys].all fun result =>
    match result,failure with
    | .ok out,none => out.state == state && out.signals == signals
    | .error e,some (index,key,issue) =>
      e.index == index && e.key == key && e.issue == issue &&
        e.before.state == state && e.before.signals == signals
    | _,_ => false

#guard checkReplay (0,1) [] (0,1) []
#guard checkReplay (0,1) [7] (0,1) [] (some (0,7,.unavailable 1))
#guard checkReplay (0,0) [0,2,7] (0,0) [] (some (1,2,.blockedMove 1))
#guard checkReplay (0,0) [7,0] (7,1) []
#guard checkReplay (0,0) [7,0,8,0,9] (7,4) [8,1,9,1]
#guard checkReplay (0,0) [7,0,8,0,9,6,5] (7,4) [8,1,9,1] (some (5,6,.rejected))
#guard checkReplay (0,0) [7,0,8,4] (7,4) [8,1] (some (3,4,.lostFocus 1))
#guard checkReplay (7,0) [2,5] (7,1) [] (some (1,5,.unbound))

-- Activation can make the destination available or remove it from scope.
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let screen := menu.prepareFocus changeScreen actions 0
  screen.keyOutcome 1 7 == .error (.unavailable 1) &&
    screen.keyOutcome 0 2 == .error (.blockedMove 1) &&
    screen.keyOutcome 0 5 == .error .unbound &&
    screen.keyOutcome 0 6 == .error .rejected &&
    screen.keyOutcome 0 7 == .activate 7 1 &&
    (menu.prepareFocus changeScreen actions 7).keyOutcome 0 4 == .error (.lostFocus 1)

#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let observe := fun (a : Nat) (c : Change Nat Nat) => (a,c.state,c.signals)
  (List.range 8).all fun s =>
    let screen := menu.prepareFocus changeScreen actions s
    (List.range 5).all fun i => (List.range 8).all fun k =>
      screen.keyOutcomeBy observe i k == menu.keyOutcomeBy changeScreen actions observe (s,i) k &&
        match screen.step i k, menu.focusStep changeScreen actions (s,i) k with
        | .error a,.error b => a == b
        | .ok a,.ok b => a.state == b.state && a.signals == b.signals
        | _,_ => false

#guard rows (custom.moves 0) == [(0,0,4),(0,4,0),(4,0,0),(0,2,1),(0,2,4),(0,3,4)]
#guard (custom.moves 7).deterministic
#guard (custom.moves 6).step 0 0 == some 2
#guard (custom.moves 4).step 0 0 == some 3
#guard (custom.moves 0).step 0 3 == some 4
#guard match menu.focusStep game custom (0,0) 2 with
  | .error (.blockedMove 1) => true
  | _ => false
#guard match menu.focusStep game custom (0,3) 4 with
  | .error (.unavailable 3) => true
  | _ => false

-- An unavailable preferred target leaves activation and restoration intact.
-- The newly enabled target then consumes the next press without activation.
#guard match menu.focusStep game custom (0,0) 1 with
  | .ok out => out.state == (7,4) && out.signals == [10]
  | _ => false
#guard match menu.controller game custom 0 with
  | .error _ => false
  | .ok ui => match ui.runFrom ui.initial [1,0] with
    | some out => out.state == (7,1) && out.signals == [10]
    | none => false
#guard match menu.focusStep game custom (7,0) 1 with
  | .ok out => out.state == (7,1) && out.signals == []
  | _ => false
#guard match menu.focusStep game custom (0,0) 4 with
  | .ok out => out.state == (0,0) && out.signals == []
  | _ => false

-- Enumerate all subsets of seven competing rows and all eight screens.
-- Scan candidates directly for each query, then consult the original table.
private def candidates : Transitions Nat Nat :=
  [⟨0,2,1⟩,⟨0,2,3⟩,⟨0,2,4⟩,⟨0,0,2⟩,⟨1,0,4⟩,⟨2,1,0⟩,⟨3,1,1⟩]

private def live (s i : Nat) :=
  i == 0 || i == 4 || (1 ≤ i && i ≤ 3 && s.testBit (i-1))

private def check (mask s : Nat) :=
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let selected := candidates.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
  let moves := (menu.preferFocusMoves plan (fun _ => selected)).moves s
  let indexed := (menu.preferFocusMovesIndexed plan (fun _ => selected)).moves s
  rows indexed == rows moves &&
  (List.range 5).all fun i => (List.range 4).all fun k =>
    let override := selected.find? fun e =>
      e.source == i && e.action == k && live s i && live s e.target
    let fallback := (plan.moves s).find? fun e => e.source == i && e.action == k
    menu.preferredFocusTarget plan (fun _ => selected) s i k == override.map Edge.target &&
      moves.step i k == (override.or fallback).map Edge.target

#guard (List.range 128).all fun mask => (List.range 8).all (check mask)

private def high (_ : Nat) : Transitions Nat Nat :=
  [⟨0,3,1⟩,⟨4,0,0⟩,⟨0,0,1⟩,⟨0,2,1⟩]
private def low (_ : Nat) : Transitions Nat Nat :=
  [⟨0,0,3⟩,⟨0,0,2⟩,⟨0,0,4⟩,⟨0,3,1⟩,⟨4,0,4⟩,⟨0,2,1⟩]
private def layered := menu.preferFocusMoves (menu.preferFocusMoves plan low) high

-- On screen 2, widget 1 is disabled and widget 3 is outside the scope.
-- The lower layer selects 2 for key 0. Keys 2 and 3 retain their original rows.
#guard rows (layered.moves 2) == [(4,0,0),(0,0,2),(0,2,1),(0,2,4),(0,3,4)]
#guard rows (layered.moves 7) == [(0,3,1),(4,0,0),(0,0,1),(0,2,1)]
#guard match menu.focusStep game layered (2,0) 2 with
  | .error (.blockedMove 1) => true
  | _ => false
#guard match menu.focusStep game layered (2,0) 3 with
  | .ok out => out.state == (2,4) && out.signals == []
  | _ => false

-- Compare complete row order, including unshadowed fallback duplicates.
private def sameRows (upper lower : Nat → Transitions Nat Nat) :=
  let nested := menu.preferFocusMoves (menu.preferFocusMoves plan lower) upper
  let merged := menu.preferFocusMoves plan (fun s => upper s ++ lower s)
  (List.range 8).all fun s => rows (nested.moves s) == rows (merged.moves s)

#guard sameRows high low
#guard (List.range 128).all fun mask =>
  let selected := candidates.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
  (List.range (selected.length+1)).all fun n =>
    sameRows (fun _ => selected.take n) (fun _ => selected.drop n)

-- Resume after the first signal pair and keep the absolute failure position.
#guard
  match menu.replayFocus replayGame replayPlan (0,0) [7,0,8] with
  | .error _ => false
  | .ok out =>
    match menu.replayFocusFrom replayGame replayPlan 3 out.state out.signals.reverse [0,9,6,5] with
    | .error failure => failure.index == 5 && failure.issue == .rejected &&
        failure.before.signals == [8,1,9,1]
    | .ok _ => false

end GamelibTest.FocusPriority
