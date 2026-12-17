import Gamelib.Verification.Activation
import Gamelib.Interaction.Focus
import Gamelib.Verification.Reachability
import Gamelib.Verification.Search

namespace GamelibTest.Focus
open Gamelib

private inductive Key where
  | right | enter | back | other
  deriving DecidableEq

private def defaults := Transitions.selfLoops [(0,Key.right),(1,Key.right)]
private def preferred : Transitions Nat Key := [⟨0,.right,1⟩]
private def combined : Transitions Nat Key := preferred ++ defaults

#guard combined.step 0 .right == some 1
#guard combined.step 1 .right == some 1
#guard combined.step 1 .enter == none
#guard !combined.deterministic
#guard defaults.deterministic
#guard !(Transitions.selfLoops [(0,Key.right),(0,Key.right)]).deterministic

private def menu : Panel Nat Bool Unit Bool where
  viewport := ⟨0,0,60,30⟩
  widgets := [
    { id := 0, frame := ⟨0,0,30,30⟩, enabled := (!·), handle := fun _ _ => none },
    { id := 1, frame := ⟨30,0,30,30⟩, visible := (!·), handle := fun _ _ => none },
    { id := 2, frame := ⟨0,0,60,30⟩, visible := id, handle := fun _ _ => none }]

private def game : Gamelib.System Bool Bool Nat :=
  ⟨false,fun s openDialog =>
    if s == openDialog then none else some ⟨openDialog,if openDialog then [1,2] else [3]⟩⟩

private def plan : FocusPlan Nat Bool Key Bool where
  moves := fun dialog => if dialog then [⟨2,.right,0⟩,⟨2,.right,2⟩] else [⟨0,.right,1⟩]
  activate := fun _ i k => match i,k with
    | 1,.enter => some true
    | 2,.back | 2,.right | 0,.back => some false
    | _,_ => none
  restore := fun _ _ _ dialog => if dialog then 2 else 1

private def issue (x : Bool × Nat) (k : Key) :=
  match menu.focusStep game plan x k with
  | .error e => some e
  | .ok _ => none

#guard issue (true,2) .right == some (.blockedMove 0)
#guard issue (false,2) .back == some (.unavailable 2)
#guard issue (false,0) .back == some .rejected
#guard issue (false,0) .other == some .unbound

-- Keep the background visible and enabled while trapping focus inside the dialog.
private def modal := {plan with inScope := fun dialog i => !dialog || i == 2}
private def layered : Panel Nat Bool Unit Bool :=
  {menu with widgets := menu.widgets.map fun w => {w with enabled := fun _ => true}}
#guard layered.focusOrder true == [0,2]
#guard layered.focusScope modal true == [2]
#guard match layered.focusStep game modal (true,2) .right with
  | .error (.blockedMove 0) => true
  | _ => false
#guard match layered.focusStep game modal (true,2) .back with
  | .ok out => out.state == (false,1)
  | _ => false

private def broken := {plan with restore := fun _ i _ _ => i}
#guard match menu.focusStep game broken (false,1) .enter with
  | .error (.lostFocus 1) => true
  | _ => false

#guard match menu.controller game plan 2 with
  | .error (.unavailable 2) => true
  | _ => false
#guard match ({menu with widgets := menu.widgets ++ menu.widgets}).controller game plan 0 with
  | .error .invalidPanel => true
  | _ => false

private def required (_ : Bool) (i : Nat) : List Key :=
  match i with
  | 0 => [.right]
  | 1 => [.enter]
  | _ => [.back]

#guard match menu.controller game plan 0 with
  | .error _ => false
  | .ok ui =>
    ui.findRoute [.right,.enter,.back] 2 (·.1) == .found [.right,.enter] &&
    ui.findRoute [.right,.enter,.back] 1 (·.1) == .cutoff &&
    ui.findRoute [.right,.back] 2 (·.1) == .unreachable &&
    (ui.replay [.right,.enter,.back]).any (fun c => c.state == (false,1) && c.signals == [1,2,3]) &&
    (ui.replay [.right,.enter,.right]).isNone &&
    (ui.violation [.right,.enter,.back] 4 [menu.requiredKeys game plan required]).isNone

-- Rejected activations do not appear in the search graph. Check the required
-- key at its source to recover the route to the broken control.
#guard match menu.controller game broken 0 with
  | .error _ => false
  | .ok ui =>
    (ui.violation [.right,.enter,.back] 4 [menu.requiredKeys game broken required]).map
      Trace.actions == some [.right]

private def device : List Key := [.right,.enter,.back]
#guard (menu.diagnoseRequiredKeys game plan 0 device required 3).toOption == some .unreachable
#guard (menu.diagnoseRequiredKeys game broken 0 [.right] required 0).toOption == some .cutoff
#guard (menu.diagnoseRequiredKeys game broken 0 [.right] required 1).toOption ==
  some (.found [.right] (false,1) (.enter,.lostFocus 1))
#guard (menu.diagnoseRequiredKeys game broken 0 [] required 2).toOption == some .unreachable
#guard (menu.diagnoseRequiredKeys game plan 0 [] (fun _ _ => [.right,.back,.other]) 0).toOption ==
  some (.found [] (false,0) (.back,.rejected))
#guard (menu.diagnoseRequiredKeys game plan 0 [] (fun _ _ => [.other,.back]) 0).toOption ==
  some (.found [] (false,0) (.other,.unbound))
#guard (menu.diagnoseRequiredKeys game plan 0 device
    (fun s i => if s then [.back,.right] else required s i) 2).toOption ==
  some (.found [.right,.enter] (true,2) (.right,.blockedMove 0))
#guard menu.diagnoseRequiredKeys game plan 2 [] required 0 matches .error (.unavailable 2)
#guard ({menu with widgets := menu.widgets ++ menu.widgets}).diagnoseRequiredKeys
  game plan 0 device required 0 matches .error .invalidPanel

-- There are three reachable focus positions, so paths of length at most two
-- cover every shortest setup. Compare every device subset and local key choice.
private def compareKeyReports (config : FocusPlan Nat Bool Key Bool) : Bool := Id.run do
  let .ok ui := menu.controller game config 0 | return false
  for mask in [:8] do
    let setup := device.zipIdx.filterMap fun (k,n) => if mask.testBit n then some k else none
    let paths := [[]] ++ setup.map (fun a => [a]) ++
      setup.flatMap fun a => setup.map fun b => [a,b]
    for code in [:64] do
      let needs := fun (_ : Bool) (i : Nat) => [(device ++ [.other])[code / 4^i % 4]?.getD .other]
      let expected := paths.findSome? fun path => do
        let out ← ui.replay path
        let k ← (needs out.state.1 out.state.2).head?
        match menu.focusStep game config out.state k with
        | .error why => some (RouteReport.found path out.state (k,why))
        | .ok _ => none
      let actual := (menu.diagnoseRequiredKeys game config 0 setup needs 3).toOption
      if actual != some (expected.getD .unreachable) then return false
  return true

#guard compareKeyReports plan
#guard compareKeyReports broken

private def layers : Panel Nat Nat Unit Key where
  viewport := ⟨0,0,60,30⟩
  widgets := (List.range 6).map fun i =>
    { id := i, frame := ⟨0,0,30,30⟩, handle := fun _ _ => none }

private def dialogs : Gamelib.System Nat Key Nat where
  initial := 0
  step s key := match key with
    | .enter => if s < 2 then some ⟨s+1,[s+1]⟩ else none
    | .back => some ⟨s-1,[s-1]⟩
    | .other => some ⟨0,[9]⟩
    | .right => some ⟨s,[8]⟩

private def nav : FocusPlan Nat Nat Key Key where
  moves s := [⟨2*s,.right,2*s+1⟩]
  activate _ _ k := some k
  inScope s i := i / 2 == s
  restore _ _ _ t := 2*t

private def effect (_ : Nat) (k : Key) (_ : Nat) : FocusEffect :=
  match k with
  | .enter => .push
  | .back => .pop
  | .other => .clear
  | .right => .stay

private def run (ks : List Key) : Option (Nat × List Nat × Nat × List Nat) :=
  match layers.modalController dialogs nav effect 0 with
  | .error _ => none
  | .ok ui => (ui.replay ks).map fun (out : Change (FocusHistory Nat Nat × Nat) Nat) =>
    (out.state.1.screen,out.state.1.callers,out.state.2,out.signals)

private def nested : List Key := [.right,.enter,.right,.enter]
#guard run nested == some (2,[3,1],4,[1,2])
#guard run (nested ++ [.back]) == some (1,[1],3,[1,2,1])
#guard run (nested ++ [.back,.back]) == some (0,[],1,[1,2,1,0])
#guard run (nested ++ [.other]) == some (0,[],0,[1,2,9])
#guard run (nested ++ [.other,.back]) == none
#guard run (nested ++ [.enter]) == none
#guard run [.enter,.right,.right,.back] == some (0,[],0,[1,8,0])
#guard run [.back] == none
#guard match layers.modalController dialogs nav effect 0 with
  | .ok ui => ui.findRoute [.right,.enter,.back] 4 (fun x => x.1.callers == [3,1]) ==
      .found nested
  | .error _ => false

private def disabled (ids : List Nat) :=
  {layers with widgets := layers.widgets.map fun (w : Widget Nat Nat Unit Key) =>
    {w with enabled := fun _ => !ids.contains w.id}}

-- Disabled, hidden or out-of-scope callers cannot receive focus.
private def closing : FocusHistory Nat Nat × Nat := (⟨2,[3,1]⟩,4)
#guard match (disabled [3]).modalStep dialogs nav effect closing .back with
  | .ok out => out.state == (⟨1,[1]⟩,2) && out.signals == [1]
  | _ => false
#guard match (disabled [2,3]).modalStep dialogs nav effect closing .back with
  | .error (.lostFocus 2) => true
  | _ => false
#guard match layers.modalStep dialogs nav effect (⟨2,[0,1]⟩,4) .back with
  | .ok out => out.state == (⟨1,[1]⟩,2)
  | _ => false
#guard match layers.modalStep dialogs nav effect (⟨0,[]⟩,0) .back with
  | .error .rejected => true
  | _ => false

private def hidden : Panel Nat Nat Unit Key :=
  {layers with widgets := layers.widgets.map fun (w : Widget Nat Nat Unit Key) =>
    {w with visible := fun _ => w.id != 3}}

#guard match hidden.modalStep dialogs nav effect closing .back with
  | .ok out => out.state == (⟨1,[1]⟩,2)
  | _ => false

-- Reaching the same screen from different buttons must keep distinct callers.
#guard run [.right,.enter,.back] == some (0,[],1,[1,0])
#guard run [.enter,.back] == some (0,[],0,[1,0])

-- The same visible list position should survive a changed filter when its
-- previous ID vanishes. An ID that remains available takes priority.
private def listPanel : Panel Nat Nat Unit Nat where
  viewport := ⟨0,0,60,60⟩
  widgets := (List.range 6).map fun i =>
    { id := i, frame := ⟨0,10*i,60,10⟩, handle := fun _ _ => none }

private def filters : FocusPlan Nat Nat Nat Nat where
  moves _ := []
  activate _ _ mask := some mask
  inScope mask id := mask.testBit id

private def applyFilter : System Nat Nat Nat :=
  ⟨63,fun before after => some ⟨after,[before,after]⟩⟩

private def checkIndex (before after : Nat) :=
  let rows := fun (mask : Nat) => (List.range 6).filter mask.testBit
  let dst := rows after
  (rows before).zipIdx.all fun (i,pos) =>
    let expected := if after.testBit i then some i else (dst.drop pos).head?.or dst.getLast?
    match listPanel.focusStep applyFilter (listPanel.keepFocusIndex filters) (before,i) after with
    | .ok out => expected == some out.state.2 && out.state.1 == after && out.signals == [before,after]
    | .error (.lostFocus id) => dst.isEmpty && id == i
    | _ => false

#guard (List.range 64).all fun before => (List.range 64).all (checkIndex before)

#guard match menu.controller game (menu.keepFocusIndex broken) 0 with
  | .ok ui => (ui.replay [.right,.enter,.back]).any fun out =>
    out.state == (false,0) && out.signals == [1,2,3]
  | _ => false
#guard match menu.focusStep game (menu.keepFocusIndex broken) (true,2) .right with
  | .error (.blockedMove 0) => true
  | _ => false

-- A valid saved caller overrides the plan. With a stale caller and a stale
-- preferred ID, use the former position in the new dialog's scope.
#guard match layers.modalStep dialogs (layers.keepFocusIndex nav) effect closing .back with
  | .ok out => out.state == (⟨1,[1]⟩,3)
  | _ => false
#guard match (disabled [2]).modalStep dialogs ((disabled [2]).keepFocusIndex nav) effect
    (⟨2,[0,1]⟩,5) .back with
  | .ok out => out.state == (⟨1,[1]⟩,3) && out.signals == [1]
  | _ => false
#guard match layers.focusStep dialogs (layers.keepFocusIndex nav) (0,1) .enter with
  | .ok out => out.state == (1,2)
  | _ => false

private def guarded := menu.reserveNavigation plan fun dialog =>
  if dialog then [.right] else [.right,.right,.enter]

-- The second right and enter stay on widget 1. Back still closes the dialog.
#guard (guarded.moves false).deterministic
#guard !(guarded.moves true).deterministic
#guard match menu.controller game guarded 0 with
  | .error _ => false
  | .ok ui => match ui.runFrom ui.initial [.right,.right,.enter] with
    | some out => out.state == (false,1) && out.signals == []
    | none => false
#guard match menu.focusStep game guarded (true,2) .back with
  | .ok out => out.state == (false,1) && out.signals == [3]
  | _ => false
#guard match menu.focusStep game guarded (true,2) .right with
  | .error (.blockedMove 0) => true
  | _ => false
#guard match menu.focusStep game guarded (false,2) .enter with
  | .error (.unavailable 2) => true
  | _ => false

private def checkReserved (mask : Nat) (screen : Bool) :=
  let buttons : List Key := [.right,.enter,.back,.other]
  let keys := buttons.zipIdx.filterMap fun (k,n) => if mask.testBit n then some k else none
  let updated := menu.reserveNavigation plan (fun _ => keys ++ keys)
  let observe := fun (result : Except (FocusIssue Nat) (Change (Bool × Nat) Nat)) =>
    match result with
    | .error e => Sum.inl e
    | .ok out => Sum.inr (out.state,out.signals)
  (List.range 4).all fun i => buttons.all fun k =>
    let original := menu.focusStep game plan (screen,i) k
    let live := if screen then i == 2 else i < 2
    let edge := k == .right && (if screen then i == 2 else i == 0)
    let expected := if live && keys.contains k && !edge then .ok ⟨(screen,i),[]⟩ else original
    observe (menu.focusStep game updated (screen,i) k) == observe expected

#guard (List.range 16).all fun mask => [true,false].all (checkReserved mask)

private abbrev Event := PanelInput Key Unit
private def clickable : Panel Nat Bool Unit Bool :=
  {menu with widgets := menu.widgets.map fun w => {w with handle := fun _ _ => some (w.id == 1)}}
private def original : FocusPlan Nat Bool Key Bool :=
  {plan with moves := fun s => plan.moves s ++ [⟨0,.other,0⟩]}
private def reserved (dialog : Bool) : List Key :=
  if dialog then [.right,.enter] else [.right,.back,.other]
private def trim := clickable.stripBoundary game original reserved (false,0)
private def clickAt (x : Nat) : Event := .click ⟨(),(),(x,10)⟩

-- Keep a declared self-loop even when it emits nothing.
#guard trim [.key .other,.key .back,.key .right,.key .right] == [.key .other,.key .right]
#guard trim [.key .back,clickAt 40,.key .enter,.key .back,.key .back] ==
  [clickAt 40,.key .back]
#guard trim [clickAt 40,.key .enter,clickAt 10,.key .back] == [clickAt 40,clickAt 10]
-- A blocked move or missed click ends filtering before the next reserved key.
#guard trim [clickAt 40,.key .right,.key .enter] == [clickAt 40,.key .right,.key .enter]
#guard trim [.key .back,clickAt 60,.key .back] == [clickAt 60,.key .back]

private def events : List Event :=
  [.key .right,.key .enter,.key .back,.key .other,clickAt 10,clickAt 40,clickAt 60]

private def playMixed (pad : FocusPlan Nat Bool Key Bool) (path : List Event) := do
  let ui ← (clickable.mixedController game pad 0).toOption
  let out ← ui.replay path
  return (out.state,out.signals)

#guard playMixed original (trim [clickAt 40,.key .enter,.key .back,.key .back]) ==
  some ((false,1),[1,2,3])

#guard events.all fun a => events.all fun b => events.all fun c => events.all fun d =>
  let path := [a,b,c,d]
  let short := trim path
  trim short == short &&
    playMixed original short == playMixed (clickable.reserveNavigation original reserved) path

end GamelibTest.Focus
