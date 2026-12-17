import Gamelib.Time.RateTarget

namespace GamelibTest.RateTarget
open Gamelib Gamelib.Capacity

private def shifts : List (Booking Bool Rat) :=
  [⟨true,5/2,{ start := 3, stop := 5 }⟩,
   ⟨false,100,{ start := 1, stop := 10 }⟩,
   ⟨true,-9,{ start := 5, stop := 8 }⟩]

#guard firstTotal? true shifts List.sum 0 5 == some 5
#guard firstTotal? true shifts List.sum 3 5 == some 2
#guard firstTotal? true shifts List.sum 4 (5/2) == some 1
#guard firstTotal? true shifts List.sum 0 (5 + 1/10^20) == none
#guard firstTotal? true shifts List.sum 5 1 == none
#guard firstTotal? true shifts List.sum 5 (-1) == some 0
#guard firstTotal? true shifts List.sum 3 0 == some 0
#guard firstTotal? true shifts (fun xs => xs.sum + 1) 5 2 == some 29
#guard firstTotal? true shifts (fun _ => 2/3) (10^15) (10^20 + 1) == some (15*10^19+2)

-- Five one-tick rates from {-2,0,3}. The rate stays zero after tick four.
private def compare (i : Nat) : Bool :=
  let ticks := List.range 5
  let rates : List Rat := ticks.map fun t =>
    match (i / 3^t) % 3 with
    | 0 => -2
    | 1 => 0
    | _ => 3
  let rows : List (Booking Unit Rat) := rates.zipIdx.map fun (r,t) =>
    ⟨(),r,⟨t,t+1,by omega⟩⟩
  (List.range 6).all fun start =>
    (List.range 6).all fun n =>
      let goal := (n : Rat) * 3/2
      let direct := (List.range (6-start)).find? fun d =>
        goal ≤ ((rates.drop start).take d).sum
      firstTotal? () rows.reverse List.sum start goal == direct

#guard (List.range 243).all compare

-- The total reaches five at the deadline and falls below it one tick later.
#guard !(firstTotal? true shifts List.sum 3 5).any (· ≤ 1)
#guard (firstTotal? true shifts List.sum 3 5).any (· ≤ 2)
#guard (firstTotal? true shifts List.sum 3 5).any (· ≤ 3)
#guard integralRatOn true shifts 3 3 List.sum == -4

example (bound : Nat) :
    (firstTotal? true shifts List.sum 3 5).any (· ≤ bound) ↔
      ∃ d ≤ bound, 5 ≤ integralRatOn true shifts 3 d List.sum :=
  (firstTotal_spec true shifts List.sum 3 5).by_deadline bound

end GamelibTest.RateTarget
