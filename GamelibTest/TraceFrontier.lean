import Gamelib.Verification.Search.Trace

open Gamelib

namespace GamelibTest.TraceFrontier

private def game : System Nat Nat Nat :=
  ⟨0, fun s a =>
    if a == 2 && s == 0 then none
    else some ⟨(s + a) % 3, if a == 0 then [] else [s, a]⟩⟩

private def words (choices : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
    let rest := words choices n
    choices.flatMap fun a => rest.map (a :: ·)

private def agrees (choices : List Nat) (depth : Nat) : Bool :=
  let expected := (words choices depth).filterMap fun actions =>
    (game.replay actions).map fun out => (actions, out.state, out.signals)
  let actual := (game.frontier choices depth).map fun t =>
    (t.actions, t.outcome.state, t.outcome.signals)
  actual == expected

#guard [[], [2], [0, 1], [2, 1, 0], [1, 0, 1, 2]].all fun choices =>
  (List.range 6).all (agrees choices)

#guard (game.frontier [1, 0, 1] 1).map (·.actions) == [[1], [0], [1]]

private def alternating : System Nat Nat Nat :=
  ⟨0, fun s a =>
    if a == s % 2 then some ⟨s + 1, [2 * s, 2 * s + 1]⟩ else none⟩

#guard (game.frontier [2] 100000).isEmpty
#guard match alternating.frontier [1, 0] 100000 with
  | [t] => t.outcome.state == 100000 && t.actions == (List.range 100000).map (· % 2) &&
      t.outcome.signals == List.range 200000
  | _ => false

end GamelibTest.TraceFrontier
