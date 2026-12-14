import Gamelib.Interaction.Basic
import Gamelib.Verification.Observation
import Gamelib.Interaction.Interface
import Gamelib.Time.Schedule

namespace GamelibTest.Interaction
open Gamelib

private def button (id : Nat) (enabled : Bool) : Widget Nat Bool Unit Nat where
  id := id
  frame := ⟨1,1,2,2⟩
  visible active := id == 1 || active
  enabled _ := enabled
  handle _ _ := some id

private def panel : Panel Nat Bool Unit Nat :=
  ⟨⟨0,0,3,3⟩, [button 1 true, button 2 false]⟩
#guard panel.valid
#guard !({panel with widgets := [button 1 true, button 1 false]} : Panel Nat Bool Unit Nat).valid
#guard panel.binding.resolve false ⟨(),(),(2,2)⟩ == some 1
#guard panel.binding.resolve true ⟨(),(),(2,2)⟩ == none
#guard panel.binding.resolve false ⟨(),(),(3,2)⟩ == none
#guard panel.focusOrder true == [1]
#guard panel.conflicts true == [(1,2)] && (panel.conflicts false).isEmpty
#guard panel.smallTargets true (2,3) == [1] && (panel.smallTargets true (2,2)).isEmpty

private def closed : Interval Nat := ⟨1,3,by decide⟩
private def slot : Window := ⟨1,3,by decide⟩
#guard during closed (· == true) [⟨3,true⟩]
#guard !during closed (· == true) [⟨3,false⟩,⟨4,true⟩]
#guard slot.active 1 && !slot.active 3
#guard conflictsWith ⟨1,"A",slot⟩ ⟨1,"B",{start := 2, stop := 5}⟩
#guard !conflictsWith ⟨1,"A",slot⟩ ⟨1,"B",{start := 3, stop := 5}⟩
#guard !conflictsWith ⟨1,"A",slot⟩ ⟨2,"B",slot⟩
#guard continuousHold 4 10 3 1 == 0 && continuousHold 4 10 4 1 == 11
private def cycle : Cycle := ⟨3,2,by decide⟩
#guard cycle.count 2 == 0 && cycle.count 3 == 1 && cycle.count 5 == 2
#guard (prioritize (· % 2) [⟨2,0⟩,⟨1,3⟩,⟨1,1⟩,⟨1,4⟩]).map Timed.event == [4,3,1,0]

private def modal : Gamelib.System Bool Bool String where
  initial := false
  step shown openIt := if shown == openIt then none
    else some ⟨openIt,[if openIt then "open" else "close","sync"]⟩

-- Play a warning only on the first rejection in a run. Reset on success.
private def warning (repeatSound : Bool) (warned shown key : Bool)
    (out : Option (Change Bool String)) : Change Bool String :=
  match out with
  | some _ => ⟨false,["click"]⟩
  | none => ⟨true,if warned && !repeatSound then [] else
      [if shown && key then "already open" else "already closed"]⟩

private def noisy := modal.withFeedback false (warning true)
private def quiet := modal.withFeedback false (warning false)
private def repeated (x : Bool × Bool) (_ : Bool)
    (out : Option (Change (Bool × Bool) (String ⊕ String))) :=
  if x.2 && out.any (fun c => c.state.2 && !(c.signals.filterMap Sum.getRight?).isEmpty)
  then some "repeat" else none

#guard noisy.findInputIssue repeated [false,true] 1 == .cutoff
#guard noisy.findInputIssue repeated [false,true] 2 == .found [false,false]
#guard quiet.findInputIssue repeated [false,true] 4 == .unreachable
#guard (quiet.replay [false,false,true,true,true,false]).any fun c =>
  c.state == (false,false) && c.signals == [
    .inr "already closed",.inl "open",.inl "sync",.inr "click",
    .inr "already open",.inl "close",.inl "sync",.inr "click"]
#guard modal.acceptedInputs false [false,false,true,true,true,false] == [true,false]
#guard modal.acceptedInputs true [true,true,false] == [false]
#guard modal.acceptedInputs false (List.replicate 100000 false) == []

-- A stale dismissal flag hides the hint on reopening a cancelled dialog.
private def hints (broken : Bool) := modal.withFeedback false fun cancelled _ openIt out =>
  if out.isNone then ⟨cancelled,[]⟩
  else if openIt then ⟨false,if broken && cancelled then [] else ["hint"]⟩
  else ⟨true,[]⟩

private def missingHint (x : Bool × Bool) (a : Bool)
    (out : Option (Change (Bool × Bool) (String ⊕ String))) :=
  if !x.1 && a && out.any (fun c => !(c.signals.contains (.inr "hint")))
  then some "missing hint" else none

#guard (hints true).findInputIssue missingHint [false,true] 3 == .found [true,false,true]
#guard (hints false).findInputIssue missingHint [false,true] 3 == .unreachable

end GamelibTest.Interaction
