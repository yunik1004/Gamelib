import Gamelib.Core.SublistCost
import Gamelib.Core.SublistCost.Length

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

-- Enumerate masks with the first row in the most significant bit.
-- The first minimum then skips the earliest differing entry, even at price zero.
private def comparePrices (table prices : Nat) : Bool := Id.run do
  let xs := [1,2,4]
  let accept := fun ys : List Nat => table.testBit ys.sum
  let cost := fun n : Nat => prices / 3^(n/2) % 3
  let mut best := none
  let mut lowest := 7
  for mask in [:8] do
    let candidate := xs.filter fun n => mask.testBit (2 - n/2)
    let total := (candidate.map cost).sum
    if accept candidate && total < lowest then
      lowest := total
      best := some candidate
  for budget in [:7] do
    let expected := if lowest ≤ budget then best else none
    unless cheapest? cost xs accept budget == expected do return false
  return true

#guard (List.range 256).all fun table => (List.range 27).all (comparePrices table)

-- Once the selected suffix costs zero, every equally priced earlier choice loses.
#guard cheapest? (fun _ => 0) [1,2,3] enough 0 == some [2,3]
#guard cheapest? (fun _ => 0) [1,2,3] enough 50 == some [2,3]

-- Zero adds no value. Three would qualify, but costs more than either budget.
private def price (n : Nat) := if n == 2 then 1 else n
private def positive (xs : List Nat) := xs.any (· != 0)
private def keep (n : Nat) := n == 1 || n == 2

example (budget : Nat) (small : budget ≤ 1) :
    cheapest? price ([1,0,3,2].filter keep) positive budget =
      cheapest? price [1,0,3,2] positive budget := by
  apply cheapest_filter
  intro x mem removed affordable before after
  have zero : x = 0 := by
    simp [keep,price] at mem removed affordable
    grind
  simp [positive,zero]

#guard cheapest? price ([1,0,3,2].filter keep) positive 1 == some [2]
#guard cheapest? price ([1,0,3,2].filter keep) positive 0 == none

#guard cheapest? (fun _ => 0) (List.range 100000) positive 0 == some [99999]
#guard cheapest? id (List.range 100000) List.isEmpty 0 == some []
#guard cheapest? id (List.replicate 100000 4) positive 3 == none
#guard cheapest? id (List.replicate 99998 4 ++ [1,2]) enough 3 == some [1,2]

-- The winning pair in the tail costs the same as every other pair.
example (x y z : Nat) (budget : Nat) (chosen : List Nat)
    (hit : cheapest? (fun _ => 0) [x,y,z] enough budget = some chosen) :
    cheapest? (fun _ => 0) [y,z] enough budget = some chosen := by
  apply cheapest_skip (fun _ => 0) hit [y,z] (List.Sublist.refl _) (by simp [enough])
  clear hit
  induction chosen with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons (a := a),List.sum_cons,Nat.zero_add]; exact ih

private def suffix (n : Nat) :=
  let xs := List.replicate n 0 ++ List.replicate n 1
  cheapestUpward? (fun x => if x == 0 then n else 1) xs
    (fun ys => decide (n ≤ ys.length)) n
    (fun _ _ sub ok => decide_eq_true (Nat.le_trans (of_decide_eq_true ok) sub.length_le))

#guard suffix 512 == some (List.replicate 512 1)

private def fits (xs : List Nat) := decide (xs.length ≤ 2)

private theorem downward (xs ys : List Nat) (sub : xs.Sublist ys) (ok : fits ys) : fits xs :=
  decide_eq_true (Nat.le_trans sub.length_le (of_decide_eq_true ok))

#guard cheapestBetween? id [3,2,1] enough fits 3 upward downward == some [2,1]
#guard cheapestBetween? id [3,2,1] enough fits 2 upward downward == none
#guard cheapestBetween? (fun _ => 0) [3,2,1] enough fits 0 upward downward == some [2,1]

#guard [32,33].all fun n =>
  let xs := List.replicate (n - 3) 4 ++ [1,2,1]
  [1,2].all fun budget =>
    let expected := if budget == 2 then some [2,1] else none
    cheapest? price xs enough budget == expected &&
      cheapestBetween? price xs enough fits budget upward downward == expected

#guard cheapestBetween? (fun _ => 0) (List.range 100000) (fun ys => !ys.isEmpty)
    fits 0 (by
      intro xs ys sub h
      cases ys <;> simp_all) downward == some [99999]

#guard
  let xs := List.range 3000
  cheapestBetween? (fun _ => 1) xs (fun ys => decide (3000 ≤ ys.length))
    (fun ys => decide (ys.length ≤ 3000)) 3000
    (fun _ _ sub ok => decide_eq_true (Nat.le_trans (of_decide_eq_true ok) sub.length_le))
    (fun _ _ sub ok => decide_eq_true (Nat.le_trans sub.length_le (of_decide_eq_true ok))) ==
    some xs

private theorem sum_mono {xs ys : List Nat} (sub : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

private def bounded (xs : List Nat) (cost : Nat → Nat) (lo hi budget : Nat) :=
  cheapestBetween? cost xs (fun ys => decide (lo ≤ ys.sum)) (fun ys => decide (ys.sum ≤ hi))
    budget
    (fun _ _ sub ok => decide_eq_true (Nat.le_trans (of_decide_eq_true ok) (sum_mono sub)))
    (fun _ _ sub ok => decide_eq_true (Nat.le_trans (sum_mono sub) (of_decide_eq_true ok)))

-- Compare the selected lists as well as their costs, including inconsistent bounds.
#guard [[], [1,2,3,4], [0,1,2,1,3], [4,3,2,1]].all fun xs =>
  [id, fun _ => 0, fun n => n % 3].all fun cost =>
    (List.range 12).all fun lo =>
      (List.range 12).all fun hi =>
        (List.range 7).all fun budget =>
          bounded xs cost lo hi budget ==
            cheapest? cost xs (fun ys => decide (lo ≤ ys.sum ∧ ys.sum ≤ hi)) budget

#guard bounded (List.replicate 64 1) id 64 64 64 == some (List.replicate 64 1)
#guard bounded (List.replicate 64 1) id 64 64 63 == none

private def shortest (xs : List Nat) (budget : Nat) (accept : List Nat → Bool) :=
  cheapest? (costThenLength id xs.length) xs accept (lengthBudget xs.length budget)

-- The ordinary skip rule picks the pair. The secondary objective picks the singleton.
#guard cheapest? id [2,1,1] (fun xs => xs.sum == 2) 2 == some [1,1]
#guard shortest [2,1,1] 2 (fun xs => xs.sum == 2) == some [2]
#guard shortest [2,1,1] 1 (fun xs => xs.sum == 2) == none
#guard shortest [3,1,1] 3 (fun xs => decide (2 ≤ xs.sum)) == some [1,1]
#guard shortest [0,0] 0 enough == some [0,0]
#guard shortest [] 0 List.isEmpty == some []
#guard cheapest? (costThenLength (fun _ => 0) 3) [1,2,3] enough (lengthBudget 3 0) ==
  some [2,3]

end GamelibTest.SublistCost
