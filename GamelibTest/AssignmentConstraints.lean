import Gamelib.Verification.Assignment.Picks
import Gamelib.Verification.Assignment.Choices
import Gamelib.Verification.Assignment.Constraints

namespace GamelibTest.AssignmentConstraints
open Gamelib.Assignment

#guard decide (Picks (A := Nat) [] [])
#guard decide (Picks [[1,2],[2]] [2,2])
#guard !decide (Picks [[1],[]] [1,2])
#guard !decide (Picks [[1],[2]] [1])
#guard !decide (Picks [[1]] [1,2])
#guard decide (Valid (· < ·) [[1],[2,3]] [1,2])
#guard !decide (Valid (· < ·) [[1],[2],[1]] [1,2,1])

-- Each item is a predicate, so the checker cannot compare items for equality.
private def orderedSlots := checkChoices
  (fun a b => decide (a.2 < b.2)) (fun _ : Nat → Bool => [0,1,2]) (fun e => e.1 e.2)

private def available (n : Nat) := n != 1
#guard orderedSlots [available,available] [0,2]
#guard !orderedSlots [available,available] [2,0]
#guard !orderedSlots [available,available] [0,1]
#guard !orderedSlots [available,available] [0,3]
#guard !orderedSlots [available,available] [0]
#guard !orderedSlots [available] [0,2]

-- Distinct requests can have identical rows. Keep the same occurrences as
-- isolation that rebuilds every trial from its original requests.
private def compareIsolation (mask : Nat) :=
  let items := [0,1,2,3,4]
  let options := fun i : Nat => [0,1].filter fun j => mask.testBit (2*i+j)
  let distinct := fun a b : Nat => a != b
  let run := fun xs : List Nat => solve distinct (xs.map options)
  let expected := isolate (fun xs => (run xs).isSome) items
  conflict distinct options items == some expected &&
    match solveOrConflict distinct options items with
    | .ok _ => false
    | .error core => core == expected

#guard (List.range 1024).all compareIsolation
#guard conflict (fun a b : Nat => a != b) (fun _ : Nat => [0,1]) [0,1,2,3,4] == some [2,3,4]

private def unique (a b : Nat) := a != b
private def limited (i : Nat) := if i == 0 || i == 3 then [] else [i % 2]

-- Discarding the diagnostic keeps the exact solution, including choice order.
example {A X : Type} (compatible : A → A → Bool) (options : X → List A) (items : List X) :
    (solveOrConflict compatible options items).toOption = solve compatible (items.map options) := by
  refine solveOrConflict_elim compatible options items ?_ ?_ <;> exact fun _ hit _ => hit.symm

example (items : List Nat) :
    (solve unique (items.map limited)).isSome ↔ Feasible unique limited items :=
  solve_isSome_iff unique limited items

#guard solveOrConflict unique limited [] matches .ok []
#guard solveOrConflict unique limited [1,2] matches .ok [1,0]
#guard solveOrConflict unique limited [1,1] matches .error [1,1]

-- A later conflict takes priority over an earlier empty row.
#guard conflict unique limited [0,1,3,2,4] == some [2,4]
#guard conflict unique limited [0,1,3,2,5] == some [3]
#guard conflict unique limited [1,5,0,3] == some [3]
#guard conflict unique limited [1,2] == none
#guard solveOrConflict unique limited [0,1,3,2,4] matches .error [2,4]
#guard solveOrConflict unique limited [0,1,3,2,5] matches .error [3]

-- A missing final row rules out every choice in a wide first row.
#guard (solve unique ([List.range 10000] ++ List.replicate 10000 [0] ++ [[]])).isNone
#guard conflict unique limited (List.replicate 50000 1 ++ [3,2,5]) == some [3]
#guard solveOrConflict unique limited (List.replicate 50000 1 ++ [3,2,4]) matches .error [2,4]

private def allow (_ _ : Nat × Nat) := true
private def rows := [[(0,1),(1,2),(0,3),(1,2)],[(2,4)]]
private def above (n : Nat) : Restriction (Nat × Nat) := ⟨0, fun x => n < x.2⟩
private def pin (i : Nat) := Restriction.pin Prod.fst i 0 (A := Nat × Nat)

-- Removing the first occurrence of key zero changes the order of supported keys.
#guard supportWith allow Prod.fst above rows [] 0 == [0,1]
#guard supportWith allow Prod.fst above rows [1] 0 == [1,0]
#guard supportWith allow Prod.fst above rows [1,2,1] 0 == [0]
#guard restrictRows above rows [3] == some [[],[(2,4)]]
#guard restrictRows pin rows [2] == none
#guard supportWith allow Prod.fst above rows [3] 1 == []
#guard supportWith allow Prod.fst pin rows [2] 0 == []
#guard supportWith allow Prod.fst above rows [] 2 == []
#guard solveWith allow above rows [1,2] == some [(0,3),(2,4)]
#guard solveWith allow above rows [3] == none

-- Reference search applies one request before recurring on the remaining requests.
private def sequential {A R : Type} (ok : A → A → Bool) (rule : R → Restriction A)
    (domains : List (List A)) : List R → Option (List A)
  | [] => solve ok domains
  | r :: rs =>
    if (rule r).row < domains.length then
      sequential ok rule (domains.modify (rule r).row (List.filter (rule r).accepts)) rs
    else none

example {A R : Type} (ok : A → A → Bool) (rule : R → Restriction A)
    (domains : List (List A)) (requests : List R) :
    solveWith ok rule domains requests = sequential ok rule domains requests := by
  induction requests generalizing domains with
  | nil => rfl
  | cons r rest ih =>
    simp only [solveWith,restrictRows,sequential]
    split
    · exact ih _
    · rfl

end GamelibTest.AssignmentConstraints
