import Gamelib.Verification.Modal

namespace ModalTest
open Gamelib

inductive Key where
  | launch | openMore | cycle | close | reset
  deriving Repr, DecidableEq

open Key

private def menu : Panel Nat Nat Unit Key where
  viewport := ⟨0,0,40,40⟩
  widgets := (List.range 3).map fun i =>
    { id := i, frame := ⟨0,0,40,40⟩, handle := fun _ _ => none }

private def game : Gamelib.System Nat Key Key where
  initial := 0
  step s a := match s,a with
    | 0,.launch => some ⟨1,[a]⟩
    | 1,.openMore => some ⟨2,[a]⟩
    | 2,.cycle | 2,.close | 1,.reset => some ⟨1,[a]⟩
    | _,_ => none

private def plan : FocusPlan Nat Nat Key Key where
  moves _ := []
  activate _ _ k := some k
  inScope s i := s == i
  restore _ _ _ s := s

private def effect (_ : Nat) (k : Key) (_ : Nat) : FocusEffect :=
  match k with
  | .reset => .clear
  | .cycle => .stay
  | .close => .pop
  | _ => .push

private def keys := [launch,openMore,cycle,close,reset]

#guard match menu.modalController game plan effect 0 with
  | .error _ => false
  | .ok ui =>
    ui.focusOverflow keys 0 0 == .cutoff &&
    ui.focusOverflow keys 1 0 == .found [launch] &&
    ui.focusOverflow keys 3 2 == .cutoff &&
    ui.focusOverflow keys 4 2 == .found [launch,openMore,cycle,openMore] &&
    ui.focusOverflow [launch,openMore,close] 3 2 == .unreachable &&
    menu.findFocusGrowth game plan effect ui keys 1 2 == some ([launch],[openMore,cycle]) &&
    (menu.findFocusGrowth game plan effect ui keys 0 4).isNone &&
    (menu.findFocusGrowth game plan effect ui keys 4 1).isNone &&
    (menu.findFocusGrowth game plan effect ui [launch,openMore,close,reset] 8 8).isNone

#guard match menu.modalController game plan effect 0 with
  | .error _ => false
  | .ok ui =>
    let check := menu.checkFocusGrowth game plan effect ui keys
    check [launch] [openMore,cycle] &&
    check [launch] [openMore,close,openMore,cycle] &&
    !check [launch] [openMore,close] &&
    !check [launch] [reset,openMore,cycle] &&
    !check [launch,openMore] [close,openMore,cycle,openMore] &&
    !check [launch] [openMore] && !check [launch] [] && !check [openMore] [openMore,cycle] &&
    !menu.checkFocusGrowth game plan effect ui [launch,openMore] [launch] [openMore,cycle] &&
    (ui.replay (launch :: (List.replicate 100 [openMore,cycle]).flatten)).any fun out =>
      out.state.1.callers.length == 101 && out.state.2 == 1 && out.signals.length == 201

#guard match menu.modalController game plan effect 0 with
  | .error _ => false
  | .ok ui =>
    let check := menu.nesting game plan effect ui
    check [] 0 0 == .bounded 0 [] &&
    check [launch,openMore,close] 2 0 == .bounded 2 [launch,openMore] &&
    check keys 1 2 == .unbounded [launch] [openMore,cycle] &&
    check keys 1 1 == .throughLimit 1 [launch] &&
    check keys 0 2 == .throughLimit 0 []

private def navigation : FocusPlan Nat Nat Key Key where
  moves _ := [⟨0,cycle,1⟩,⟨1,cycle,2⟩,⟨2,close,0⟩]
  activate _ _ k := some k

#guard (menu.focusPaths navigation 0 0 [cycle,close] [0]).toOption == some [
  ⟨0,.found [],.found []⟩,⟨1,.found [cycle],.found [cycle,close]⟩,
  ⟨2,.found [cycle,cycle],.found [close]⟩]

-- The same device can enter every widget but cannot leave the last two.
#guard (menu.focusPaths navigation 0 0 [cycle] [0]).toOption == some [
  ⟨0,.found [],.found []⟩,⟨1,.found [cycle],.unreachable⟩,
  ⟨2,.found [cycle,cycle],.unreachable⟩]

private def restricted := {navigation with
  inScope := fun _ i => i != 1
  moves := fun _ => [⟨0,cycle,1⟩,⟨0,cycle,2⟩,⟨2,close,0⟩]}

-- The first move is blocked. Neither the duplicate nor activation can replace it.
#guard (menu.focusPaths restricted 0 0 [cycle,close,launch] [0]).toOption == some [
  ⟨0,.found [],.found []⟩,⟨2,.unreachable,.found [close]⟩]
#guard match menu.focusPaths restricted 0 1 [] [] with
  | .error (.unavailable 1) => true
  | _ => false
#guard match ({menu with widgets := menu.widgets ++ menu.widgets}).focusPaths restricted 0 0 [] [] with
  | .error .invalidPanel => true
  | _ => false
#guard (menu.focusPaths restricted 0 0 [] [1]).toOption == some [
  ⟨0,.found [],.unreachable⟩,⟨2,.unreachable,.unreachable⟩]

-- Exhaust all 64 single-key tables on three widgets. Index 3 is a blocked move.
private def checkTable (code : Nat) :=
  let nav := {navigation with
    moves := fun _ => (List.range 3).map fun i => ⟨i,cycle,(code / 4^i) % 4⟩}
  let paths := [[],[cycle],[cycle,cycle]]
  let shortest := fun (start goal : Nat) =>
    match menu.controller game nav start with
    | .error _ => RouteResult.invalidCertificate
    | .ok ui =>
      match paths.find? (fun path => (ui.replay path).any (·.state == (0,goal))) with
      | none => .unreachable
      | some path => .found path
  (List.range 3).all fun start =>
    (menu.focusPaths nav 0 start [cycle] [start]).toOption ==
      some ((List.range 3).map fun i => ⟨i,shortest start i,shortest i start⟩)

#guard (List.range 64).all checkTable

private def probes := [(cycle,close),(close,cycle)]

#guard menu.focusReturnIssue navigation 0 0 probes == some ⟨cycle,close,1,.activation close⟩
#guard menu.focusReturnIssue navigation 0 1 probes == some ⟨cycle,close,2,.redirected 0⟩
#guard menu.focusReturnIssue restricted 0 0 probes == none
#guard menu.focusReturnIssue restricted 0 2 probes == some ⟨close,cycle,0,.blocked 1⟩
#guard menu.focusReturnIssue {navigation with activate := fun _ _ _ => none} 0 0 probes ==
  some ⟨cycle,close,1,.unbound⟩
#guard menu.focusReturnIssue navigation 0 0 [(cycle,launch),(cycle,close)] ==
  some ⟨cycle,launch,1,.activation launch⟩

private def changing := {navigation with
  moves := fun s => if s == 2 then navigation.moves s else []
  activate := fun _ _ k => if k == cycle || k == close then none else some k}

#guard match menu.controller game changing 0 with
  | .error _ => false
  | .ok ui =>
    menu.findFocusReturnIssue changing ui keys probes 1 == .cutoff &&
    menu.findFocusReturnIssue changing ui keys probes 2 == .found [launch,openMore] &&
    menu.findFocusReturnIssue changing ui [launch] probes 2 == .unreachable &&
    menu.findFocusReturnIssue changing ui keys [] 0 == .unreachable

-- Two independent transition tables. A rejected forward key or a self-loop
-- imposes no obligation. Otherwise replay both inputs on the controller.
private def checkReturns (a b : Nat) :=
  let table := fun (code : Nat) (k : Key) =>
    (List.range 3).map fun i => Edge.mk i k ((code / 4^i) % 4)
  let nav := {navigation with
    moves := fun _ => table a cycle ++ table b close
    activate := fun _ _ _ => none}
  (List.range 3).all fun start =>
    match menu.controller game nav start with
    | .error _ => false
    | .ok ui => probes.all fun pair =>
      let expected := match ui.replay [pair.1] with
        | none => true
        | some next => next.state.2 == start ||
          (ui.replay [pair.1,pair.2]).any (·.state == (0,start))
      (menu.focusReturnIssue nav 0 start [pair]).isNone == expected

#guard (List.range 64).all fun a => (List.range 64).all (checkReturns a)

end ModalTest
