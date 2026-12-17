import Gamelib.Simulation.StateAudit

namespace GamelibTest.StateAudit
open Gamelib

private def game : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s a =>
    if a > 2 then none
    else some ⟨if a = 0 then 0 else s+a,[a,s]⟩⟩

private def cap (limit s : Nat) : Option Nat :=
  if s > limit then some (s-limit) else none

#guard game.firstStateIssue? (cap 1) [] == none
#guard ({game with initial := 4}).firstStateIssue? (cap 1) [] == some (.initial 4 3)
#guard ({game with initial := 4}).firstStateIssue? (cap 1) [3] == some (.initial 4 3)
#guard game.firstStateIssue? (cap 1) [1,3,2] == some (.rejected 1 1 3)
#guard game.firstStateIssue? (cap 1) [1,2,3] == some (.after 1 2 3 2)
#guard game.endpoint 0 [2,0] == some 0
#guard game.firstStateIssue? (cap 1) [2,0] == some (.after 0 2 2 1)
#guard game.firstStateIssue? (cap 2) [2,0] == none

private def paths : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let tails := paths n
    (List.range 4).flatMap fun a => tails.map (a :: ·)

private def reference (limit : Nat) (xs : List Nat) : Option (System.StateIssue Nat Nat Nat) :=
  xs.zipIdx.findSome? fun (a,i) => do
    let s ← game.endpoint 0 (xs.take i)
    match game.endpoint 0 (xs.take (i+1)) with
    | none => some (.rejected i s a)
    | some t => (cap limit t).map (.after i a t)

#guard ((List.range 6).flatMap paths).all fun xs =>
  (List.range 5).all fun limit => game.firstStateIssue? (cap limit) xs == reference limit xs

#guard game.firstStateIssue? (cap 99999) (List.replicate 100000 1) ==
  some (.after 99999 1 100000 1)

end GamelibTest.StateAudit
