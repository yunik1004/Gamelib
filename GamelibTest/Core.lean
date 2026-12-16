import Gamelib.Core.Grouping
import Gamelib.Core.Pareto
import Gamelib.Core.Threshold
import Gamelib.Core.Scale
import Gamelib.Core.History
import Gamelib.Core.Structure

namespace GamelibTest.Core
open Gamelib

private def rewards : Distribution Nat := ⟨[(0,1), (10,3), (99,0)], by decide⟩
#guard rewards.expectation (fun n => n) == 15/2
#guard rewards.probability (· > 0) == 3/4
#guard rewards.draw ⟨0, by decide⟩ == 0
#guard rewards.draw ⟨3, by decide⟩ == 10
#guard rewards.probability (· == 99) == 0

private inductive Meter
private inductive Second
private def rate : Rate Meter Second := ⟨3/2⟩
#guard (⟨"id"⟩ : Key Meter) != ⟨"other"⟩
#guard rate == ⟨3/2⟩
#guard (reprStr (⟨"id"⟩ : Key Meter)).contains "id"
#guard (reprStr rate).contains "value"
#guard (reprStr (rate.apply ⟨3⟩)).contains "value"
#guard rate.apply ⟨3⟩ == ⟨9/2⟩
#guard Rounding.down.scale (-1/3) 5 == -2
#guard Rounding.up.scale (-1/3) 5 == -1
#guard approach 10 3 8 == 3 && approach 3 10 (-1) == 3
#guard (Scale.mk (-3) 4 (by decide)).adjust 0 (-5) == -3
#guard !(Tuning.mk "t" "s" 1 0 2).valid

#guard nearestRank 0 [1] == none && nearestRank 101 [1] == none
#guard nearestRank 90 [] == none && nearestRank 100 [5,1,3] == some 5
#guard Crossing.reach.fires 2 1 2 && !Crossing.exceed.fires 2 1 2
#guard Crossing.exceed.fires 2 2 3 && !Crossing.reach.fires 2 2 3
#guard countTime [(0,99),(2,3),(3,1)] == 9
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
  Threshold.findWith? run limit == expected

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

private def grouped := groupByKey Prod.fst [("b",1),("a",3),("b",2),("b",1)]
#guard grouped.keys == ["a","b"]
#guard grouped.getD "b" [] == [("b",1),("b",2),("b",1)]
#guard grouped.getD "missing" [] == []

#guard keyConflict? Prod.fst Prod.snd ([] : List (String × Nat)) == none
#guard keyConflict? Prod.fst Prod.snd [("a",1),("a",1),("b",1)] == none
#guard keyConflict? Prod.fst Prod.snd [("b",1),("a",3),("b",1),("b",2),("a",1)] ==
  some (("b",1),("b",2))

private def lookupCost := memoBy (fun n : Nat => n%4) [1,5,2,1]
  (fun n => if n%4 == 2 then none else some (n%4+1)) (by
    intro x y eq
    simp only [eq])

#guard lookupCost.run 9 == some 2
#guard lookupCost.run 6 == none
#guard lookupCost.run 7 == some 4

end GamelibTest.Core
