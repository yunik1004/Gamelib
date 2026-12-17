import Gamelib.Time.Runs.Merge

namespace GamelibTest.RunComparison
open Gamelib

private def splitHint := [Window.mk 4 8,Window.mk 1 4,Window.mk 3 5,Window.mk 4 8]
private def hint := [Window.mk 1 8]

#guard Window.firstDifference? splitHint hint == none
#guard Window.firstDifference? [] [] == none
#guard Window.firstDifference? hint [] == some 1
#guard Window.firstDifference? [] [Window.mk 0 1] == some 0
#guard Window.firstDifference? hint [Window.mk 1 7] == some 7
#guard Window.firstDifference? hint [Window.mk 1 4,Window.mk 5 8] == some 4
#guard Window.firstDifference? (splitHint ++ [Window.mk (10^30) (10^30+1)]) hint == some (10^30)

example : Window.firstDifference? splitHint hint = none := by
  rw [Window.firstDifference?_eq_none]
  intro t
  simp [splitHint,hint,Window.active]
  omega

-- Each of two slots is empty or holds one of the ten nonempty windows in [0,4).
private def histories : List (List Window) :=
  let slots := [[]] ++ (List.range 4).flatMap fun i =>
    (List.range 5).filterMap fun j => if h : i < j then some [Window.mk i j h] else none
  slots.flatMap fun a => slots.map (a ++ ·)

private def agrees (xs ys : List Window) : Bool :=
  let first := (List.range 5).find? fun t => xs.any (·.active t) != ys.any (·.active t)
  Window.firstDifference? xs ys == first && (Window.runs xs == Window.runs ys) == first.isNone

#guard histories.length == 121
#guard histories.all fun xs => histories.all (agrees xs)

private def longPrefix (n : Nat) : Bool :=
  let shared := (List.range n).map fun i => Window.mk (2*i) (2*i+1) (by omega)
  Window.firstDifference? shared (shared ++ [Window.mk (2*n) (2*n+1) (by omega)]) == some (2*n)

#guard longPrefix 100000

end GamelibTest.RunComparison
