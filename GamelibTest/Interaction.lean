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

private def cropped := panel.clip ⟨2,1,4,4⟩
#guard cropped.hit false (1,1) == none
#guard cropped.hit false (2,1) == some 1
#guard cropped.hit true (2,1) == none
#guard cropped.binding.resolve false ⟨(),(),(2,2)⟩ == some 1
#guard cropped.binding.resolve true ⟨(),(),(2,2)⟩ == none
#guard cropped.binding.resolve false ⟨(),(),(1,1)⟩ == none
#guard cropped.viewport == ⟨2,1,1,2⟩
#guard !cropped.valid && cropped.focusOrder true == [1]
#guard ((cropped.clip ⟨0,0,2,2⟩).hit false (2,1)).isNone
#guard (cropped.clip ⟨0,0,2,2⟩).focusOrder false == [1]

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

-- Muting the dialog sound leaves opening, closing and rejection unchanged.
private def decorate (audible : Bool) (shown openIt : Bool) (c : Change Bool String) :
    Change Bool String :=
  ⟨audible,[if c.state then "show" else "hide"] ++
    if audible && shown != openIt then ["click"] else []⟩

private def setAudio (_ shown enabled : Bool) : Change Bool String :=
  ⟨enabled,[if shown then "panel" else "background",if enabled then "sound" else "mute"]⟩

private def displayed := modal.withPresentation true decorate setAudio

#guard (displayed.replay [.inr false,.inr true]).any fun c =>
  c.state == (false,true) && c.signals ==
    [.inr "background",.inr "mute",.inr "background",.inr "sound"]
#guard (displayed.replay [.inl true,.inr false,.inl false]).any fun c =>
  c.state == (false,false) && c.signals == [
    .inl "open",.inl "sync",.inr "show",.inr "click",.inr "panel",.inr "mute",
    .inl "close",.inl "sync",.inr "hide"]
#guard (displayed.replay [.inr false,.inl false,.inl true]).isNone
#guard (displayed.replay [.inl true,.inr false,.inl true]).isNone
#guard (displayed.runFrom (true,false) [.inl false]).any fun c =>
  c.state == (false,false) && c.signals == [.inl "close",.inl "sync",.inr "hide"]

private def compareTrace (path : List (Bool ⊕ Bool)) :=
  [true,false].all fun shown => [true,false].all fun audible =>
    let expected := modal.runFrom shown (path.filterMap Sum.getLeft?)
    let actual := displayed.runFrom (shown,audible) path
    actual.map (fun c => (c.state.1,c.signals.filterMap Sum.getLeft?)) ==
      expected.map (fun c => (c.state,c.signals))

private def traces (path : List (Bool ⊕ Bool)) : Nat → Bool
  | 0 => compareTrace path
  | n+1 => compareTrace path && [.inl true,.inl false,.inr true,.inr false].all
      fun input => traces (input :: path) n

example : traces [] 6 = true := by native_decide

end GamelibTest.Interaction
