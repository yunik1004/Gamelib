import Gamelib.Interaction.Focus
import Gamelib.Interaction.FocusScroll

open Gamelib
namespace GamelibTest.FocusScroll

private inductive Key where
  | down | back | openDialog
  deriving DecidableEq

private def menu : Panel Nat Bool Unit Unit where
  viewport := ⟨0,0,80,120⟩
  widgets := [
    {id := 0,frame := ⟨0,0,80,20⟩,handle := fun _ _ => none},
    {id := 1,frame := ⟨0,50,80,20⟩,handle := fun _ _ => none},
    {id := 2,frame := ⟨0,100,80,20⟩,visible := id,handle := fun _ _ => none}]

private def game : Gamelib.System Bool Unit Nat :=
  ⟨false,fun s _ => some ⟨!s,[1]⟩⟩

private def plan : FocusPlan Nat Bool Key Unit where
  moves := fun _ => [⟨0,.down,1⟩,⟨1,.back,0⟩]
  activate := fun _ i k => if i == 1 && k == Key.openDialog then some () else none
  restore := fun _ _ _ _ => 2

private def layout : Gamelib.FocusScroll Bool Nat where
  screen := fun _ => ⟨4,8,80,60⟩
  overlays := fun dialog _ => if dialog then [⟨4,58,80,10⟩] else []

private def keys := [Key.down,.back,.openDialog]
private def path := [Key.down,.openDialog]
private def bare := {layout with overlays := fun _ _ => []}
private def far := {bare with companions := fun _ i =>
  if i == 1 then [⟨0,0,80,20⟩] else []}
private def tiny := {bare with screen := fun _ => ⟨0,0,80,19⟩}

private def check :=
  match menu.controller game plan 0 with
  | .error _ => false
  | .ok ui =>
    layout.findIssueReport menu ui keys 1 == RouteReport.cutoff &&
    layout.findIssueReport menu ui keys 2 == RouteReport.found path (true,2) ScrollIssue.obscured &&
    layout.findIssueReport menu ui [.down,.back] 3 == RouteReport.unreachable &&
    tiny.findIssueReport menu ui keys 0 == RouteReport.found [] (false,0) ScrollIssue.noRoom &&
    far.findIssueReport menu ui keys 1 == RouteReport.found [Key.down] (false,1) ScrollIssue.noRoom &&
    layout.findIssue menu ui keys 1 == RouteResult.cutoff &&
    layout.findIssue menu ui keys 2 == RouteResult.found path &&
    layout.findIssue menu ui [.down,.back] 3 == RouteResult.unreachable &&
    layout.diagnose menu ui path == some ((true,2),ScrollIssue.obscured) &&
    (layout.diagnose menu ui [.openDialog]).isNone &&
    (layout.diagnose menu ui [.down]).isNone &&
    bare.findIssue menu ui keys 3 == RouteResult.unreachable &&
    far.findIssue menu ui keys 1 == RouteResult.found [Key.down] &&
    far.diagnose menu ui [.down] == some ((false,1),ScrollIssue.noRoom) &&
    tiny.findIssue menu ui keys 0 == RouteResult.found [] &&
    tiny.diagnose menu ui [] == some ((false,0),ScrollIssue.noRoom)

#guard check
#guard match layout.resolve menu (false,2) (0,0) with
  | .error .unavailable => true
  | _ => false
#guard (bare.resolve menu (true,2) (0,0)).toOption == some (0,60)
#guard (layout.resolve menu (false,1) (0,35)).toOption == some (0,35)

end GamelibTest.FocusScroll
