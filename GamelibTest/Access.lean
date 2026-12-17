import Gamelib.Interaction.Focus.Extension
import Gamelib.Verification.Focus.Audit
import Gamelib.Verification.Focus.Repair
import Gamelib.Verification.Focus.Trap
import Gamelib.Interaction.Access
import Gamelib.Verification.Search

namespace GamelibTest.Access
open Gamelib

private def menu : Panel Nat Bool Bool Nat where
  viewport := ⟨0,0,100,100⟩
  widgets := [
    { id := 0, frame := ⟨0,0,30,30⟩, handle := fun key _ => if key then some 7 else none },
    { id := 1, frame := ⟨30,0,30,30⟩, enabled := (!·), handle := fun _ _ => some 8 },
    { id := 2, frame := ⟨60,0,30,30⟩, handle := fun _ _ => some 9 },
    { id := 3, frame := ⟨0,0,30,30⟩, visible := id, enabled := fun _ => false,
      handle := fun _ _ => none }]
private def confirm : Target Nat Bool Nat := ⟨0,true,(12,12),7⟩
#guard menu.diagnose false confirm == none
#guard menu.diagnose true confirm == some (.blocked 3)
#guard menu.diagnose false { confirm with point := (100,12) } == some .outside
#guard menu.diagnose false { confirm with point := (90,12) } == some .uncovered
#guard menu.diagnose false { confirm with control := false } == some .unbound
#guard menu.diagnose false { confirm with expected := 8 } == some .wrongAction
#guard menu.diagnose true ⟨1,true,(31,1),8⟩ == some .disabled
#guard menu.unnamed false (fun n => if n == 2 then " " else "label") == [2]

private def moves : Transitions Nat Bool := [⟨0,true,1⟩,⟨1,true,2⟩,⟨2,false,0⟩]
#guard (menu.focusAudit false moves 0 [2]).stranded == []
#guard (menu.focusAudit true moves 0 [2]).unreachable == [2]
#guard (menu.focusAudit true moves 0 [2]).stranded == [0]

-- A blocked first binding cannot reveal a shadowed target.
#guard (menu.focusAudit true (moves ++ [Edge.mk 0 true 2]) 0 [2]).unreachable == [2]

#guard (menu.focusAudit false (moves ++ [Edge.mk 0 true 2]) 0 [2]).collisions == [(0,true)]

private def scopedPlan : FocusPlan Nat Bool Bool Nat where
  moves _ := moves ++ [⟨0,true,2⟩]
  activate _ _ _ := none
  inScope _ i := i != 1

#guard menu.focusPlanAudit scopedPlan false 1 [true] [2] matches .error (.unavailable 1)
#guard {menu with widgets := menu.widgets ++ menu.widgets}.focusPlanAudit scopedPlan false 0 [] []
  matches .error .invalidPanel
#guard (menu.focusPlanAudit scopedPlan false 0 [true] [2]).toOption ==
  some ⟨[],[],[2],[0]⟩
#guard (menu.focusPlanAudit scopedPlan false 0 [] [0,1]).toOption ==
  some ⟨[],[1],[2],[]⟩
#guard (menu.focusPlanAudit {scopedPlan with inScope := fun _ _ => true}
    false 0 [true,true] [2]).toOption == some ⟨[(0,true)],[],[],[]⟩

private def loopPlan : FocusPlan Nat Bool Bool Nat where
  moves _ := [⟨0,true,1⟩,⟨1,true,2⟩,⟨2,true,1⟩,⟨2,false,0⟩]
  activate _ _ _ := none

private def confirmPlan : FocusPlan Nat Bool Bool Nat :=
  { loopPlan with activate := fun _ i key => if i == 1 && !key then some 7 else none }

private def extended := menu.addFocusMoves confirmPlan false [true,false]
  [⟨1,false,0⟩,⟨0,true,2⟩,⟨0,false,3⟩,⟨0,false,2⟩,⟨0,false,1⟩]

#guard (extended.moves false).step 1 false == none
#guard extended.activate false 1 false == some 7
#guard (extended.moves false).step 0 true == some 1
#guard (extended.moves false).step 0 false == some 2
#guard (extended.moves true).step 0 false == none
#guard !menu.canAddMove confirmPlan false [true] ⟨0,false,2⟩

private def trapped : FocusPlan Nat Bool Bool Nat :=
  { confirmPlan with moves := fun _ => [⟨0,true,1⟩,⟨1,true,2⟩,⟨2,true,1⟩] }

private def proposals : Transitions Nat Bool :=
  [⟨1,false,0⟩,⟨2,true,0⟩,⟨2,false,0⟩]

private def price (e : Edge Nat Bool) := if e.source == 2 && !e.action then 3 else 0

#guard menu.repairFocus? trapped false 0 [true,false] [0] proposals price 2 matches .ok none
#guard menu.repairFocus? trapped false 0 [true,false] [0] proposals price 3 matches
  .ok (some [⟨2,false,0⟩])
#guard menu.repairFocus? trapped false 0 [true] [0] proposals price 3 matches .ok none
#guard menu.repairFocus? trapped false 0 [true,false] [] proposals price 3 matches .ok none
#guard menu.repairFocus? trapped true 1 [true,false] [0] proposals price 3 matches
  .error (.unavailable 1)
#guard menu.repairFocus? loopPlan false 0 [true,false] [0] proposals price 0 matches .ok (some [])

private def blank : FocusPlan Nat Bool Bool Nat := {loopPlan with moves := fun _ => []}

-- A reserved activation is the only proposed route to widget 0.
#guard menu.repairFocus? trapped false 1 [true,false] [0]
  (⟨1,false,0⟩ :: List.replicate 40 ⟨2,false,1⟩) (fun _ => 0) 0 matches .ok none
#guard menu.repairFocus? blank false 0 [] [0] [] price 0 matches .ok (some [])
#guard menu.repairFocus? blank true 1 [] [] [] price 0 matches .error (.unavailable 1)
#guard {menu with widgets := menu.widgets ++ menu.widgets}.repairFocus?
  blank false 0 [] [] [] price 0 matches .error .invalidPanel

private def detour : Transitions Nat Bool := [⟨1,true,2⟩,⟨1,false,0⟩,⟨2,false,0⟩]

-- Reaching widget 2 creates a second obligation. The first row alone traps focus there.
private def viaTab : Transitions Nat Bool := [⟨1,true,2⟩,⟨2,false,0⟩]
#guard menu.repairFocus? blank false 1 [true,false] [0] viaTab price 2 matches .ok none
#guard menu.repairFocus? blank false 1 [true,false] [0] viaTab price 3 matches
  .ok (some [⟨1,true,2⟩,⟨2,false,0⟩])
#guard menu.repairFocus? blank false 1 [true,false] [0] detour price 3 matches
  .ok (some [⟨1,false,0⟩])
#guard menu.repairFocus? blank false 1 [true,false] [0] [⟨1,true,0⟩,⟨1,false,0⟩]
  (fun _ => 1) 1 matches .ok (some [⟨1,false,0⟩])
#guard menu.repairFocus? blank false 1 [true,false] [0] [⟨1,true,0⟩,⟨1,false,0⟩]
  (fun e => if e.action then 1 else 2) 2 matches .ok (some [⟨1,true,0⟩])

#guard menu.diagnoseFocusTrap loopPlan false 0 [true] [0] 0 matches .ok .cutoff
#guard menu.diagnoseFocusTrap loopPlan false 0 [true] [0] 1 matches .ok (.found [true] 1 [1,2])
#guard menu.diagnoseFocusTrap loopPlan false 0 [true,false] [0] 0 matches .ok .unreachable
#guard menu.diagnoseFocusTrap loopPlan false 1 [true] [0] 0 matches .ok (.found [] 1 [1,2])
#guard menu.diagnoseFocusTrap scopedPlan false 0 [true] [2] 0 matches .ok (.found [] 0 [0])
#guard menu.diagnoseFocusTrap scopedPlan false 1 [] [2] 1 matches .error (.unavailable 1)
#guard {menu with widgets := menu.widgets ++ menu.widgets}.diagnoseFocusTrap
  loopPlan false 0 [] [] 0 matches .error .invalidPanel

-- Three live widgets admit a simple path of at most two moves.
private def checkFocusAudit (n : Nat) : Bool :=
  let device := [false,true].filter fun k => n.testBit k.toNat
  let table : Transitions Nat Bool :=
    [⟨0,true,n / 16 % 4⟩,⟨0,true,2⟩,⟨1,true,n / 64 % 4⟩,
     ⟨2,false,n / 256 % 4⟩,⟨1,false,0⟩]
  let plan := {scopedPlan with
    moves := fun _ => table
    inScope := fun _ i => i == 0 || n.testBit (i+1)}
  let paths := [] :: (device.map fun k => [k]) ++ device.flatMap fun k => device.map fun j => [k,j]
  let reaches := fun i j => paths.any fun path =>
    ((menu.movement plan false i).replay path).any (·.state == j)
  let replay := fun path => (menu.movement plan false 0).replay path
  let first := paths.find? fun path => (replay path).any fun out => !reaches out.state 0
  let matchesTrap := match menu.diagnoseFocusTrap plan false 0 device [0] 2, first with
    | .ok .unreachable, none => true
    | .ok (.found path dest region), some shortest =>
      path.length == shortest.length && (replay path).any (·.state == dest) &&
        !region.contains 0 && (List.range 4).all fun i => region.contains i == reaches dest i
    | _, _ => false
  matchesTrap && match menu.focusPlanAudit plan false 0 device [2] with
  | .error _ => false
  | .ok audit => (List.range 4).all fun i =>
    audit.unreachable.contains i == ((menu.focusScope plan false).contains i && !reaches 0 i) &&
    audit.stranded.contains i == (reaches 0 i && !reaches i 2)

#guard (List.range 1024).all checkFocusAudit

private def ui : Gamelib.System Bool Bool Unit := ⟨false, fun _ visible => some ⟨visible,[]⟩⟩
#guard (ui.violation [false,true] 1 [menu.accessible (fun _ => [confirm])]).map
  Trace.actions == some [true]

#guard menu.actionArea false 0 true 7 (30,30) == some ⟨0,0,30,30⟩
#guard (menu.actionArea true 0 true 7 (1,1)).isNone
#guard (menu.actionArea true 1 true 8 (1,1)).isNone
#guard (menu.actionArea false 3 true 7 (1,1)).isNone
#guard (menu.actionArea false 0 false 7 (1,1)).isNone
#guard (menu.actionArea false 0 true 8 (1,1)).isNone
#guard (menu.actionArea false 9 true 7 (1,1)).isNone
#guard ({menu with widgets := menu.widgets ++ menu.widgets}.actionArea false 0 true 7 (1,1)).isNone

-- A second widget sends the same action but intercepts half the original hit area.
private def splitPanel : Panel Nat Bool Unit Nat := ⟨⟨10,20,6,4⟩,[
  { id := 1, frame := ⟨10,20,6,4⟩, handle := fun _ pt =>
      if pt.2 == 20 then none else if pt.1 < 12 then some 8 else some 7 },
  { id := 2, frame := ⟨14,20,2,4⟩, visible := id, handle := fun _ _ => some 7 }]⟩

#guard (splitPanel.exposed false 1 (6,4)).isSome
#guard (splitPanel.actionArea false 1 () 7 (6,4)).isNone
#guard splitPanel.actionArea false 1 () 7 (4,3) == some ⟨12,21,4,3⟩
#guard (splitPanel.actionArea true 1 () 7 (4,3)).isNone
#guard splitPanel.actionArea true 1 () 7 (2,3) == some ⟨12,21,2,3⟩
#guard splitPanel.actionArea true 1 () 8 (2,3) == some ⟨10,21,2,3⟩

private def store : Gamelib.System Bool Nat Nat := ⟨false,fun s a =>
  if a == 9 then some ⟨true,[9]⟩ else if s then none else some ⟨false,[a]⟩⟩

private def buy : ActionProbe Nat Bool Nat Bool Nat :=
  ⟨0,true,7,(3,3),fun out => !out.state && out.signals == [7]⟩
private def openCart : ActionProbe Nat Bool Nat Bool Nat :=
  ⟨2,true,9,(1,1),fun out => out.state && out.signals == [9]⟩
private def wrong : ActionProbe Nat Bool Nat Bool Nat := { openCart with accepts := fun out => out.signals == [8] }
private def cartClick : Input Unit Bool Point2 := ⟨(),true,(60,0)⟩

#guard menu.checkAction store false buy matches .ok (⟨0,0,3,3⟩,⟨false,[7]⟩)
#guard menu.checkAction store true buy matches .error .noArea
#guard menu.checkAction store true openCart matches .ok (_,⟨true,[9]⟩)
#guard menu.checkAction store false wrong matches .error (.unexpected _ ⟨true,[9]⟩)
#guard menu.firstActionIssue store true (fun _ => [openCart,buy,wrong])
  matches some (_, .noArea)
#guard menu.findActionIssue store (fun _ => [wrong]) [] 0 matches .found []
#guard menu.findActionIssue store (fun _ => [buy]) [] 1 matches .unreachable
#guard menu.findActionIssue store (fun _ => [buy]) [cartClick] 0 matches .cutoff
#guard menu.findActionIssue store (fun _ => [buy]) [cartClick] 1 matches .found [_]

private def keys : Panel Nat Nat Unit Nat := ⟨⟨0,0,2,1⟩,[
  {id := 0, frame := ⟨0,0,2,1⟩, handle := fun _ pt => some pt.1}]⟩

private def right : ActionProbe Nat Unit Nat Nat Nat :=
  ⟨0,(),1,(1,1),fun out => out.signals == [1]⟩

#guard keys.checkAction (⟨0,fun _ _ => none⟩ : Gamelib.System Nat Nat Nat) 0 right
  matches .error (.rejected ⟨1,0,1,1⟩)

-- Three states, two actions, each step either rejects or selects one of three states.
private def compareRoutes (code : Nat) :=
  let dest := fun (s a : Nat) => (code / 4^(2*s+a)) % 4
  let game : Gamelib.System Nat Nat Nat := ⟨0,fun s a =>
    let d := dest s a
    if d == 3 then none else some ⟨d,[a]⟩⟩
  let clicks := [0,1].map fun x => (⟨(),(),(x,0)⟩ : Input Unit Unit Point2)
  let paths : List (List (Input Unit Unit Point2)) := [[]] ++ clicks.map (fun i => [i]) ++
    clicks.flatMap fun i => clicks.map fun j => [i,j]
  let fails := fun (path : List (Input Unit Unit Point2)) => (path.foldl (fun s i =>
    if s == 3 then 3 else dest s i.value.1) 0) |> fun s => s != 3 && dest s 1 == 3
  let expected := paths.find? fails
  match keys.findActionIssue game (fun _ => [right]) clicks 2 with
  | .found path => fails path && expected.any (fun xs => List.length xs == path.length)
  | .unreachable => expected.isNone
  | _ => false

example : (List.range 4096).all compareRoutes = true := by native_decide

end GamelibTest.Access
