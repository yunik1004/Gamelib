import Gamelib.Core.EraseIndices
import Gamelib.Core.Foundation.Types
import Gamelib.Core.Foundation.Checks
import Gamelib.Core.Foundation.Sum
import Gamelib.Core.Grouping
import Gamelib.Core.Pareto
import Gamelib.Core.Threshold
import Gamelib.Core.Resources
import Gamelib.Core.Scale
import Gamelib.Core.History
import Gamelib.Core.Structure

namespace GamelibTest.Core
open Gamelib

#guard eraseIndices ([] : List Nat) [0,1] == []
#guard eraseIndices [2,2,5] [] == [2,2,5]
#guard eraseIndices [2,2,5] [2,1,0] == []
#guard eraseIndices ["a","b","a","c","a"] [3,0,3,5,10^30] == ["b","a","a"]
#guard
  let xs := List.range 100000
  let evens := (List.range 50000).reverse.map (2 * ·)
  eraseIndices xs (evens ++ evens) == (List.range 50000).map (fun i => 2*i+1)

#guard sumBy id ([] : List Nat) == 0
#guard sumBy id (List.range 100000) == 4999950000
#guard sumBy (fun n : Nat => (n : Rat) / 6) [1,2,2] == 5/6
#guard sumBy id ([-2,5,-3] : List Int) == 0

#guard (Interval.mk 3 3 (by decide)).mapEndpoints (· + 1) == (4,4)
#guard (Interval.mk 3 7 (by decide)).mapEndpoints (fun x => 10-x) == (7,3)

private def checks : List (Check Nat) :=
  [⟨"minimum", (· ≥ 2)⟩, ⟨"even", fun n => n % 2 == 0⟩, ⟨"minimum", (· ≥ 1)⟩]

#guard Check.passes [] 0
#guard Check.firstFailure? [] 0 == none
#guard Check.passes checks 2 && (Check.firstFailure? checks 2).isNone
#guard !Check.passes checks 1
#guard Check.firstFailure? checks 1 == some "minimum"
#guard Check.firstFailure? checks.reverse 1 == some "even"
#guard Check.firstFailure? checks 3 == some "even"
#guard Check.failures checks 0 == ["minimum","minimum"]

private def rewards : Distribution Nat := ⟨[(0,1), (10,3), (99,0)], by decide⟩
#guard rewards.expectation (fun n => n) == 15/2
#guard rewards.probability (· > 0) == 3/4
#guard rewards.draw ⟨0, by decide⟩ == 0
#guard rewards.draw ⟨3, by decide⟩ == 10
#guard rewards.probability (· == 99) == 0

private def stores : Stock Bool := fun rare => if rare then 1 else 8
private def price : Stock Bool := fun rare => if rare then 1 else 3
private theorem funded : sufficient stores price := by
  intro k
  cases k <;> decide

#guard consume stores price funded true == 0
#guard consume stores price funded false == 5

example : ¬ sufficient stores (fun _ => 2) := fun h => (by decide : ¬ 2 ≤ stores true) (h true)

private inductive Meter
private inductive Second
private inductive Frame
private def rate : Rate Meter Second := ⟨3/2⟩
#guard (⟨"id"⟩ : Key Meter) != ⟨"other"⟩
#guard rate == ⟨3/2⟩
#guard (reprStr (⟨"id"⟩ : Key Meter)).contains "id"
#guard (reprStr rate).contains "value"
#guard (reprStr (rate.apply ⟨3⟩)).contains "value"
#guard rate.apply ⟨3⟩ == ⟨9/2⟩
private def secondsPerFrame : Rate Second Frame := ⟨1/60⟩
#guard (rate.compose secondsPerFrame).apply ⟨120⟩ == ⟨3⟩
example (time : Quantity Frame Rat) :
    (rate.compose secondsPerFrame).apply time = rate.apply (secondsPerFrame.apply time) :=
  rate.compose_apply secondsPerFrame time
#guard Rounding.down.scale (-1/3) 5 == -2
#guard Rounding.up.scale (-1/3) 5 == -1
#guard approach 10 3 8 == 3 && approach 3 10 (-1) == 3
#guard (Scale.mk (-3) 4 (by decide)).adjust 0 (-5) == -3
#guard !(Tuning.mk "t" "s" 1 0 2).valid

#guard nearestRank 0 [1] == none && nearestRank 101 [1] == none
#guard nearestRank 90 [] == none && nearestRank 100 [5,1,3] == some 5
#guard Crossing.reach.fires 2 1 2 && !Crossing.exceed.fires 2 1 2
#guard Crossing.exceed.fires 2 2 3 && !Crossing.reach.fires 2 2 3
#guard countTime [] == 0
#guard countTime [(0,99),(2,3),(3,1)] == 9
#guard countTime (List.replicate 100000 (2,3)) == 600000
#guard recoverValid (· > 0) 0 2 == some 2
#guard recoverValid (· > 0) 0 0 == none
#guard latch (some 7) 11 == 7
#guard (issueSerial (fun _ => 2) 1).2 0 == 2

private def link : Relation Nat Nat := ⟨"next", fun x y => x + 1 = y⟩
private def positive : Requirement Nat := ⟨"positive", fun n => n > 0⟩
example : (link.among [1] positive).holds 0 := ⟨1, by simp, rfl, Nat.zero_lt_succ 0⟩
example : ¬(link.among [] positive).holds 0 := by simp [Relation.among]


open Gamelib.Budget in
example : solvent 4 [-4, 9, -8] ∧ ¬ solvent 3 [-4, 9, -8] := by
  simp only [solvent_iff]
  decide

#guard Gamelib.Budget.required [] == 0
#guard Gamelib.Budget.required [4, -4] == 0
#guard Gamelib.Budget.required [-3, 1, -4, 8] == 6

-- The largest deficit can occur before a final deposit or at the last settlement.
private def withdrawals : List Int := 10 :: List.replicate 100000 (-1)
#guard Budget.required withdrawals == 99990
#guard Budget.required (withdrawals ++ [100000]) == 99990
#guard Budget.closing? 99989 (withdrawals ++ [100000]) == none
#guard Budget.closing? 99990 withdrawals == some 0

example (xs ys : List Int) (h : xs.sum = 0) :
    Budget.required (xs ++ ys) = max (Budget.required xs) (Budget.required ys) := by
  simp [Budget.required_append, h]

#guard Budget.required ([5, -2] ++ [-6]) == 3
#guard Budget.required ([-6] ++ [5, -2]) == 6
#guard (Budget.closing? 3 [5, -2]).bind (Budget.closing? · [-6]) == some 0
#guard (Budget.closing? 3 [-6]).bind (Budget.closing? · [5, -2]) == none

private def fade : Gamelib.Ramp := ⟨1,0,3/2,by decide +kernel⟩
#guard ([-1,0,3/4,3/2,2].map fade.sample) == [1,1,1/2,0,0]

private def rewardsByRound : Gamelib.Growth Nat := ⟨[1,4],10,3⟩
#guard (List.range 6).map rewardsByRound.value == [1,4,10,30,90,270]
#guard (Gamelib.Growth.mk ([] : List Nat) 7 1).value 0 == 7

#guard Threshold.greatestAmong? (fun _ => true) [] == none
#guard Threshold.greatestAmong? (· ≤ 10^100) [10^101,1,10^99,0] == some (10^99)
#guard (List.range 256).all fun mask => (List.range 10).all fun cap =>
  let xs := [3,0,7,6,1,4,2,5].filter (mask.testBit ·)
  let test := fun n => decide (n < cap)
  Threshold.greatestAmong? test (xs ++ xs) == (xs.filter test).max?

#guard Threshold.greatest? (fun _ => false) 0 == none
#guard Threshold.greatest? (fun _ => true) 0 == some 0
#guard Threshold.greatest? (fun n => n ≤ 10^30) (10^60) == some (10^30)
#guard (List.range 65).all fun limit => (List.range 66).all fun target =>
  let test := fun n => decide (n < target)
  Threshold.greatest? test limit == (List.range (limit+1)).reverse.find? test

#guard Threshold.leastFrom (fun n => 12 ≤ n) 7 15 == 12
#guard Threshold.leastFrom (fun n => 7 ≤ n) 7 7 == 7
#guard Threshold.probeUpper (fun n => 5 ≤ n) 12 == 8
#guard Threshold.probeUpper (fun _ => false) 7 == 7
#guard Threshold.probeUpper (fun _ => false) 0 == 0

#guard (List.range 65).all fun limit => (List.range 66).all fun target =>
  let run := fun n => if n < target then some (n*n+1) else none
  let expected := (List.range (limit+1)).reverse.findSome? fun n => (run n).map (Prod.mk n)
  Threshold.greatestWith? run limit == expected

#guard Threshold.find? (fun _ => false) 0 == none
#guard Threshold.find? (fun _ => true) 0 == some 0
#guard Threshold.find? (fun n => 10^30 ≤ n) (10^30) == some (10^30)
#guard (List.range 65).all fun limit => (List.range 66).all fun target =>
  let test := fun n => decide (target ≤ n)
  Threshold.find? test limit == (List.range (limit+1)).find? test &&
    (target > limit || Threshold.least test limit == target)

-- The payload changes at every step, including successful upper bounds.
#guard (List.range 65).all fun limit => (List.range 66).all fun target =>
  let run := fun n => if target ≤ n then some (n*n+1) else none
  let expected := (List.range (limit+1)).findSome? fun n => (run n).map (Prod.mk n)
  Threshold.findWith? run limit == expected &&
    (run limit).all fun upper => some (Threshold.leastWith run limit upper) == expected

#guard Threshold.findWith? (fun n => if 10^30 ≤ n then some (n+1) else none) (10^60) ==
  some (10^30,10^30+1)

private def intermittent (n : Nat) := decide (3 ≤ n ∧ n ≤ 5 ∨ 9 ≤ n ∧ n ≤ 11 ∨ 18 ≤ n)
#guard (List.range 22).all fun lo => (List.range 22).all fun hi =>
  Threshold.firstBetween? intermittent lo hi [11,5,11] ==
    (List.range (hi+1)).find? (fun k => lo ≤ k && intermittent k)

private def dominates (a b : Nat × Nat × String) : Bool :=
  a.1 ≤ b.1 && a.2.1 ≤ b.2.1

#guard Pareto.frontier dominates
  [(3,3,"costly"),(1,2,"first"),(2,1,"other"),(1,2,"last"),(1,3,"slow")] ==
  [(2,1,"other"),(1,2,"last")]

private def requests := [("menu",5),("scene",3),("menu",2),("scene",7)]
#guard distinctFirstBy Prod.fst requests == [("menu",5),("scene",3)]
#guard requests.find? (fun r => r.2 == 2) == some ("menu",2)
#guard ((distinctFirstBy Prod.fst requests).find? (fun r => r.2 == 2)).isNone

section
local instance : Hashable String := ⟨fun _ => 0⟩

#guard nodupIndexed ([] : List String)
#guard nodupIndexed ["menu","scene","map"]
#guard !nodupIndexed ["menu","scene","map","menu"]
#guard !nodupIndexed ["scene","scene"]
#guard firstDuplicateIndexed? ([] : List String) == none
#guard firstDuplicateIndexed? ["menu","scene","map"] == none
#guard firstDuplicateIndexed? ["menu","scene","scene","menu"] == some (2,"scene")
#guard firstDuplicateIndexed? ["map","map","map"] == some (1,"map")

example {xs : List String} {i : Nat} {k : String}
    (hit : firstDuplicateIndexed? xs = some (i,k)) : k ∈ xs.take i := by
  obtain ⟨before, rest, rfl, rfl, _, mem⟩ := firstDuplicateIndexed?_evidence hit
  simpa using mem

example (xs : List String) : nodupIndexed xs = true ↔ xs.Nodup :=
  nodupIndexed_iff xs

example (k : String) :
    (countByKey Prod.fst requests)[k]?.getD 0 = (requests.map Prod.fst).count k :=
  countByKey_lookup Prod.fst requests k

#guard
  let rows := requests ++ [("scene",7),("map",2)]
  [rows,rows.reverse].all fun xs =>
    let counts := countByKey Prod.fst xs
    counts["menu"]? == some 2 && counts["scene"]? == some 3 &&
      counts["map"]? == some 1 && counts["missing"]? == none

example (price : Nat) : distinctFirstBy Prod.fst (("scene",price) :: requests) =
    [("scene",price),("menu",5)] := by
  rw [distinctFirstBy_cons]
  congr 1
  dsimp only
  native_decide
end

-- The index distinguishes later occurrences even when their keys match.
private def firstPositions (keys : List Nat) : Bool :=
  let expected := keys.zipIdx.filter fun (k,i) => !(keys.take i).contains k
  let repeated := keys.zipIdx.find? fun (k,i) => (keys.take i).contains k
  let actual := distinctFirstBy Prod.fst keys.zipIdx
  let table := firstByKey Prod.fst Prod.snd keys.zipIdx
  let prepared := Grouping.Internal.buildFirst Prod.fst Prod.snd keys.zipIdx
  ([0,1,2,3].all fun k => prepared[k]? == table[k]? && table[k]? == expected.lookup k) &&
    nodupIndexed keys == decide keys.Nodup &&
    firstDuplicateIndexed? keys == repeated.map Prod.swap &&
    actual == expected && distinctFirst keys == expected.map Prod.fst &&
    distinctFirstBy Prod.fst actual == actual && distinctFirstBy id keys == distinctFirst keys

private def keySequences : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (keySequences n).flatMap fun xs => [0,1,2].map (· :: xs)

#guard (List.range 8).all fun n => (keySequences n).all firstPositions

private def grouped := groupByKey Prod.fst [("b",1),("a",3),("b",2),("b",1)]
#guard grouped.keys == ["a","b"]
#guard grouped.getD "b" [] == [("b",1),("b",2),("b",1)]
#guard grouped.getD "missing" [] == []

#guard keyConflict? Prod.fst Prod.snd ([] : List (String × Nat)) == none
#guard keyConflict? Prod.fst Prod.snd [("a",1),("a",1),("b",1)] == none
#guard keyConflict? Prod.fst Prod.snd [("b",1),("a",3),("b",1),("b",2),("a",1)] ==
  some (("b",1),("b",2))

-- Keep the first value, including an explicit absence. A missing key
-- and a present key with no value must remain distinguishable.
private def bindings : List (Nat × Option String) :=
  [(1,none),(2,some "jump"),(1,some "dash"),(2,none)]

#guard (firstByKey Prod.fst Prod.snd bindings)[1]? == some none
#guard (firstByKey Prod.fst Prod.snd bindings)[2]? == some (some "jump")
#guard (firstByKey Prod.fst Prod.snd bindings)[3]? == none
#guard (firstByKey Prod.fst Prod.snd bindings.reverse)[1]? == some (some "dash")

private def lookupCost := memoBy (fun n : Nat => n%4) [1,5,2,1]
  (fun n => if n%4 == 2 then none else some (n%4+1)) (by
    intro x y eq
    simp only [eq])

#guard lookupCost.run 9 == some 2
#guard lookupCost.run 6 == none
#guard lookupCost.run 7 == some 4

#guard lookupCost.runMany [6,9,7,2,7] == [none,some 2,some 4,none,some 4]

example (queries : List Nat) :
    lookupCost.runMany queries = queries.map (fun n => if n%4 == 2 then none else some (n%4+1)) := by
  simp [lookupCost]

end GamelibTest.Core
