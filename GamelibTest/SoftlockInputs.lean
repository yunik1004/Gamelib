import Gamelib.Verification.Reachability.Path
import Gamelib.Verification.Model.SoftlockInputs

namespace GamelibTest.SoftlockInputs
open Gamelib

private def rooms : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s a => match s,a with
    | 0,1 | 0,2 => some ⟨1,[a]⟩
    | 1,3 => some ⟨2,[3]⟩
    | 1,4 => some ⟨3,[4]⟩
    | _,_ => none⟩
private def states := [0,1,2,3]
private def choices := [9,2,2,1,3,4]
private def exitRoom (s : Nat) := s == 3

#guard rooms.inputsForPath [] 0 [] == some []
#guard rooms.inputsForPath choices 0 [1,2] == some [2,3]
#guard rooms.inputsForPath choices 1 [3] == some [4]
#guard rooms.inputsForPath choices 0 [1,2,2] == none
#guard rooms.inputsForPath choices 0 [2] == none
#guard rooms.softlockInputs states choices exitRoom == some [2,3]
#guard rooms.softlockInputs states [1,2,3,4] exitRoom == some [1,3]
#guard (rooms.softlockInputs states choices exitRoom >>= rooms.replay).any fun c =>
  c.state == 2 && c.signals == [2,3]
#guard rooms.softlockInputs states [1,4] exitRoom == none
#guard rooms.softlockInputs states [1,3] exitRoom == some []
#guard rooms.softlockInputs states [] exitRoom == some []
#guard rooms.softlockInputs [0,1,3] choices exitRoom == none
#guard rooms.softlockInputs [1,2,3] choices exitRoom == none
#guard rooms.softlockInputs [0,1,2,3,3] choices exitRoom == none

-- All partial transition functions on three states with two inputs.
private def game (code : Nat) : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a =>
    let t := (code >>> (2 * (2*s+a))) % 4
    if t == 3 then none else some ⟨t,[]⟩⟩

-- A shortest route between two states uses at most two steps here.
private def recordings := [[],[0],[1],[0,0],[0,1],[1,0],[1,1]]

private def agrees (code : Nat) :=
  let m := game code
  let goal := fun s : Nat => s == 2
  let trapped := fun s => !recordings.any fun xs => (m.endpoint s xs).any goal
  let expected := recordings.find? fun xs => (m.endpoint 0 xs).any trapped
  m.softlockInputs [0,1,2] [0,1] goal == expected

#guard (List.range 4096).all agrees

private def menu : Nat → List Nat
  | 0 => [9,1,2,2]
  | 1 => [4]
  | _ => []

#guard (rooms.modelBy states menu).next 0 == [1,1,1]
#guard rooms.inputsForPathBy menu 0 [1,3] == some [1,4]
#guard rooms.inputsForPathBy menu 0 [1,2] == none
#guard rooms.softlockInputsBy states menu exitRoom == none
#guard rooms.softlockInputsBy states (fun s => if s == 1 then [3] else menu s)
  exitRoom == some []
#guard rooms.softlockInputsBy states (fun s => if s == 1 then [4,3] else menu s)
  exitRoom == some [1,3]
#guard rooms.softlockInputsBy [0,1] menu exitRoom == none
#guard (rooms.modelBy [0,1] menu).playable? 0 exitRoom == none

private def avoidDrop : Check Nat := ⟨"avoid drop",(· != 2)⟩
#guard rooms.certifiesBy [0,1,3] menu avoidDrop
#guard !rooms.certifies [0,1,3] choices avoidDrop
#guard rooms.endpoint 0 [1,3] == some 2
#guard rooms.endpointBy menu 0 [1,3] == none

example {xs : List Nat} {out : Change Nat Nat}
    (allowed : rooms.Permitted menu 0 xs) (run : rooms.replay xs = some out) :
    avoidDrop.test out.state :=
  rooms.certifiedBy_replay [0,1,3] menu avoidDrop (by decide) allowed run

-- Unreachable states may omit accepted inputs. Rejected inputs need no entry.
private def toggle : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s a => if a then some ⟨1-s,[]⟩ else none⟩
private def shown (s : Nat) := if s ≤ 1 then [true] else []

private theorem shown_covers (s : Nat) (reach : toggle.Reachable s) (a : Bool) (c : Change Nat Unit)
    (accepted : toggle.step s a = some c) : a ∈ shown s := by
  have small : s ≤ 1 := by
    apply toggle.invariant (· ≤ 1) (by decide) _ reach
    intro t b out _ step
    cases b <;> simp [toggle] at step
    subst out
    simp
  cases a <;> simp [toggle,shown,small] at accepted ⊢

example {s : Nat} (reach : toggle.Reachable s) : s ≤ 1 := by
  have ok := toggle.certifiedBy [0,1] shown ⟨"range",fun n => n ≤ 1⟩
    (by decide) shown_covers reach
  exact of_decide_eq_true ok

-- Enumerate recordings in input order, independently checking each menu.
private def agreesBy (code : Nat) :=
  let m := game code
  let goal := fun s : Nat => s == 2
  [0,1,2].all fun hidden =>
    let buttons := fun s => if s == hidden then [1] else [0,1]
    let trapped := fun s => !recordings.any fun xs => (m.endpointBy buttons s xs).any goal
    let expected := recordings.find? fun xs => (m.endpointBy buttons 0 xs).any trapped
    m.softlockInputsBy [0,1,2] buttons goal == expected

#guard (List.range 4096).all agreesBy

-- Inputs need no equality instance, even when several functions agree at one state.
private def stepper : Gamelib.System Nat (Nat → Nat) Unit :=
  ⟨0,fun s f => some ⟨f s,[]⟩⟩

#guard (stepper.inputsForPath [id,Nat.succ] 0 (List.range' 1 100000)).any fun xs =>
  xs.length == 100000 && stepper.endpoint 0 xs == some 100000

end GamelibTest.SoftlockInputs
