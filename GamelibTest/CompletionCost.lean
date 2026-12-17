import Gamelib.Core.CompletionCost

namespace GamelibTest.CompletionCost
open Gamelib

private def coin : Distribution Bool := ⟨[(true,1),(false,1)],by decide⟩
private def roundSteps : List (FirstHit.Attempt Bool) := [⟨2,coin⟩,⟨3,.certain true⟩]
private def pair := FirstHit.completionCosts id [roundSteps,roundSteps]

#guard pair.chanceWithin 3 == 0
#guard pair.chanceWithin 4 == 1/4
#guard pair.chanceWithin 7 == 3/4
#guard pair.minimumCost (1/2) == some 7
#guard pair.minimumCost 1 == some 10
#guard pair.minimumCost (101/100) == none
#guard pair.minimumCost (-1) == some 0
#guard (FirstHit.completionCosts (id : Bool → Bool) []).minimumCost 1 == some 0
#guard (FirstHit.completionCosts id [roundSteps,[]]).minimumCost (1/10) == none
#guard (FirstHit.completionCosts id [[⟨0,coin⟩],[⟨0,coin⟩]]).minimumCost (1/4) == some 0
#guard (FirstHit.completionCosts id [[⟨0,coin⟩],[⟨0,coin⟩]]).minimumCost (1/3) == none

-- A ticket bit chooses one of two equiprobable outcomes at each of four draws.
private def check (odds prices : Nat) :=
  let wins := fun n => odds / 3^n % 3
  let cost := fun n => (prices / 2^n % 2) * (n+1)
  let step := fun n => (⟨cost n,⟨[(true,wins n),(false,2-wins n)],by simp; omega⟩⟩ :
    FirstHit.Attempt Bool)
  let result := FirstHit.completionCosts id [[step 0,step 1],[step 2,step 3]]
  let play := fun (ticket : Nat) (budget : Nat) =>
    let rec go (i funds : Nat) : Nat → Bool
      | 0 => false
      | fuel+1 =>
        if cost i > funds then false
        else if ticket / 2^i % 2 < wins i then
          if i ≥ 2 then true else go 2 (funds-cost i) fuel
        else if i == 1 || i == 3 then false
        else go (i+1) (funds-cost i) fuel
    go 0 budget 4
  let chances := (List.range 11).map fun b =>
    (((List.range 16).countP (fun ticket => play ticket b) : Nat) : Rat) / 16
  (chances.zipIdx.all fun (p,b) => result.chanceWithin b == p) &&
    [0,1/16,1/4,1/2,3/4,1].all fun target =>
      result.minimumCost target == chances.findIdx? (fun p => target ≤ p)

example : ((List.range 81).all fun odds => (List.range 16).all (check odds)) = true :=
  by native_decide

-- Compact repeated costs after each stage, even when the number of histories is large.
private def many := FirstHit.completionCosts id (List.replicate 64 roundSteps)
#guard many.entries.length == 65
#guard many.minimumCost 1 == some 320
#guard many.chanceWithin 128 == 1 / 2^64

-- Stage order affects the first occurrence of each total in the compact distribution.
private def later : List (FirstHit.Attempt Bool) := [⟨1,coin⟩,⟨6,.certain true⟩]
#guard (FirstHit.completionCosts id [roundSteps,later]).entries ==
  [(some 3,1),(some 9,1),(some 6,1),(some 12,1)]

private def win : FirstHit.Attempt Bool := ⟨2,.certain true⟩
private def longSchedule := List.replicate 100000 (FirstHit.Attempt.mk 1 (.certain false)) ++ [win]
#guard FirstHit.costThrough longSchedule 0 == 0
#guard FirstHit.costThrough longSchedule 100000 == 100000
#guard FirstHit.costThrough longSchedule 100002 == 100002
#guard FirstHit.minimumBudget id longSchedule 1 == some 100002
#guard (FirstHit.hitCost id longSchedule).chanceWithin 100002 == 1

-- Each of the first 100,000 hit times contributes a distinct cost with weight zero.
#guard (FirstHit.completionCosts id [longSchedule,[win]]).entries == [(some 100004,1)]

-- A long list of independent stages can have just one possible total.
#guard (FirstHit.completionCosts id (List.replicate 100000 [win])).entries == [(some 200000,1)]

end GamelibTest.CompletionCost
