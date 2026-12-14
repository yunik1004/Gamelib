import Gamelib.Interaction.Focus
import Gamelib.Verification.Reachability
import Gamelib.Verification.Search

namespace GamelibTest.Focus
open Gamelib

private inductive Key where
  | right | enter | back | other
  deriving DecidableEq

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

end GamelibTest.Focus
