import Gamelib.Verification.DialogueEndings

namespace GamelibTest.DialogueEndings
open Gamelib Gamelib.Dialogue

private abbrev Story := Script Nat Unit Bool Unit Nat Nat Unit

private def story (branch : Nat → Bool → Nat) : Story where
  start := 0
  initial := ()
  page n :=
    if n ≥ 3 then .ending () n n
    else .menu () n [⟨false,4,branch n false,[]⟩,⟨true,5,branch n true,[]⟩]

private def keys := [false,true]
private def finite := story fun n skip => if skip then 3 else n+1
private def optional := story fun n leave => if n == 0 then 1 else if leave then 3 else 1
private def trap := story fun n leave => if n == 0 && leave then 3 else 1

#guard finite.completion keys 0 == .cutoff
#guard finite.completion [true] 5 == .menu []
#guard finite.completion keys 5 ==
  .bounded [.choose true] [.choose false,.choose false,.choose false]
#guard optional.completion keys 5 == .loop [.choose false] [.choose false] [.choose true]
#guard trap.completion keys 5 == .trapped [.choose false]
#guard ({finite with start := 3} : Story).completion [] 0 == .bounded [] []
#guard (story fun _ _ => 0).completion keys 5 == .trapped []

private def revisit : Script Unit Bool Unit Unit Unit Unit Unit where
  start := ()
  initial := false
  page _ := .menu () () [⟨(),(),(),[Effect.update (!·)]⟩]

#guard revisit.completion [()] 3 == .trapped []

private def once : Script Bool Bool Unit Unit Unit Unit Unit where
  start := false
  initial := false
  page
    | true => .ending () () ()
    | false => .menu () () [
        ⟨(),(),false,[Effect.require (!·), Effect.update (fun _ => true)]⟩,
        ⟨(),(),true,[Effect.require id]⟩]

#guard once.completion [()] 3 ==
  .bounded [.choose (),.choose ()] [.choose (),.choose ()]

-- Every node is at depth two or less, but the long route takes three inputs.
private def shortcut := story fun n skip =>
  if n == 0 && skip then 2 else if n == 1 && skip then 3 else n+1
#guard shortcut.completion keys 2 ==
  .bounded [.choose false,.choose true] [.choose false,.choose false,.choose false]

-- Enumerate every two-choice graph on three menus and one terminal node.
-- A simple path uses at most three inputs. A longer unfinished run repeats a menu.
private def compare : Bool := Id.run do
  for code in [:4096] do
    let next := fun (n : Nat) (a : Bool) => code / 4^(2*n + if a then 1 else 0) % 4
    let expand := fun (states : List Nat) =>
      states.flatMap fun n => if n == 3 then [] else [next n false,next n true]
    let first := expand [0]
    let second := expand first
    let third := expand second
    let trapped := (0 :: first ++ second).any fun n =>
      let one := expand [n]
      let two := expand one
      n != 3 && !(one ++ two ++ expand two).contains 3
    let loops := third.any (· != 3)
    match (story next).completion keys 4 with
    | .trapped _ => if !trapped then return false
    | .loop _ _ _ => if trapped || !loops then return false
    | .bounded short long =>
      if trapped || loops then return false
      if short.length != (if first.contains 3 then 1 else if second.contains 3 then 2 else 3) then
        return false
      if long.length != (if !third.isEmpty then 3 else if !second.isEmpty then 2 else 1) then
        return false
    | _ => return false
  return true

#guard compare

private def target (result : Nat) (_ : Unit) := result == 3

#guard finite.endingAccess keys target 0 == .cutoff
#guard finite.endingAccess [false] target 5 == .menu []
#guard optional.endingAccess keys target 5 == .available [.choose false,.choose true]
#guard finite.endingAccess keys (fun r _ => r == 4) 5 == .impossible
#guard ({finite with start := 3} : Story).endingAccess [] target 0 == .available []
#guard trap.endingAccess keys target 5 == .lost [.choose false] [.choose true]

-- Both choices reach the same page with different values of the flag.
private def flag : Script Nat Bool Bool Unit Unit Unit Unit where
  start := 0
  initial := false
  page
    | 0 => .line () () 1
    | 1 => .menu () () [⟨false,(),2,[]⟩,⟨true,(),2,[Effect.update (fun _ => true)]⟩]
    | _ => .ending () () ()

#guard flag.endingAccess keys (fun _ s => s) 2 ==
  .lost [.advance,.choose false] [.choose true]
#guard flag.endingAccess keys (fun _ _ => true) 2 == .available [.advance,.choose false]

-- The alternative from page 1 needs three inputs despite the depth-two audit.
private def detour := story fun n skip =>
  if n == 0 then (if skip then 2 else 1)
  else if n == 1 then (if skip then 4 else 0)
  else 3
#guard detour.endingAccess keys target 2 ==
  .lost [.choose false,.choose true] [.choose false,.choose true,.choose false]

-- Compare all pairs of binary menus with two endings against direct enumeration.
private def checkAccess : Bool := Id.run do
  for code in [:256] do
    let next := fun (n : Nat) (a : Bool) => code / 4^(2*n + if a then 1 else 0) % 4
    let expand := fun (states : List Nat) =>
      states.flatMap fun n => if n ≥ 2 then [] else [next n false,next n true]
    let distance := fun n =>
      if n == 2 then 0 else if (expand [n]).contains 2 then 1
      else if (expand (expand [n])).contains 2 then 2 else 3
    let first := expand [0]
    let loss := if first.any (fun n => distance n == 3) then 1
      else if (expand first).any (fun n => distance n == 3) then 2 else 0
    let script := story fun n a =>
      let k := next n a
      if k < 2 then k else k+1
    match script.endingAccess keys target 2 with
    | .impossible => if distance 0 != 3 then return false
    | .available xs => if loss != 0 || xs.length != distance 0 then return false
    | .lost xs alt =>
      if distance 0 == 3 || loss == 0 || xs.length != loss then return false
      let some prev := script.system.replay xs.dropLast | return false
      if alt.length != distance prev.state.1 then return false
    | _ => return false
  return true

#guard checkAccess

end GamelibTest.DialogueEndings
