import Gamelib.Core.SublistCost

namespace GamelibTest.SublistCost
open Gamelib.SublistCost

private def enough (xs : List Nat) := decide (2 ≤ xs.length)

private theorem upward (xs ys : List Nat) (sub : xs.Sublist ys) (ok : enough xs) : enough ys :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true ok) sub.length_le)

#guard cheapestUpward? id [4,1,2] enough 3 upward == some [1,2]
#guard cheapestUpward? id [4,1,2] enough 2 upward == none
#guard cheapestUpward? id [0,0,0] enough 0 upward == some [0,0]
#guard cheapestUpward? (fun _ => 1) [4,1,2] enough 2 upward == some [1,2]
#guard cheapestUpward? id [] enough 10 upward == none

-- Binary place values identify the eight subsequences. Test all possible
-- acceptance tables, including checks that fail after adding an entry.
private def checkTable (table : Nat) :=
  let accept := fun xs : List Nat => table.testBit xs.sum
  (List.range 8).all fun budget =>
    let expected := (List.range (budget+1)).find? table.testBit
    let result := cheapest? id [1,2,4] accept budget
    result.map List.sum == expected

#guard (List.range 256).all checkTable

private def fits (xs : List Nat) := decide (xs.length ≤ 2)

private theorem downward (xs ys : List Nat) (sub : xs.Sublist ys) (ok : fits ys) : fits xs :=
  decide_eq_true (Nat.le_trans sub.length_le (of_decide_eq_true ok))

#guard cheapestBetween? id [3,2,1] enough fits 3 upward downward == some [2,1]
#guard cheapestBetween? id [3,2,1] enough fits 2 upward downward == none
#guard cheapestBetween? (fun _ => 0) [3,2,1] enough fits 0 upward downward == some [2,1]

end GamelibTest.SublistCost
