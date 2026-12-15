import Gamelib.Simulation.AttemptPlan

namespace GamelibTest.AttemptPlan
open Gamelib

private def pair (a b : Nat) : Distribution Nat := ⟨[(a,1),(b,1)],by simp⟩
private def plan : Gamelib.AttemptPlan Nat where
  goal := (· == 3)
  next
    | 0 => some ⟨2,pair 1 2⟩
    | 1 => some ⟨1,.certain 3⟩
    | 2 => some ⟨3,pair 3 4⟩
    | 4 => some ⟨0,.certain 3⟩
    | _ => none

#guard (plan.completionCosts 0 2).chanceWithin 5 == 3/4
#guard (plan.completionCosts 0 2).minimumCost 1 == none
#guard (plan.completionCosts 0 3).minimumCost 1 == some 5
#guard (plan.outcomes 0 4 3).expectation (fun r => r.spent) == 5/2
#guard (plan.outcomes 0 4 3).probability (fun r =>
  plan.stopReason 4 3 r == some (.insufficient 3)) == 1/2
#guard plan.stopReason 5 3 ⟨3,5,3⟩ == some .success
#guard plan.stopReason 5 2 ⟨4,5,2⟩ == some .limit
#guard plan.stopReason 5 3 ⟨4,5,2⟩ == none
#guard plan.stopReason 0 1 ⟨5,0,0⟩ == some .exhausted
#guard (plan.completionCosts 3 0).minimumCost 1 == some 0
#guard (plan.completionCosts 0 0).chanceWithin 100 == 0

-- State 0 and state 1 can each transition to any of four states on either ticket.
-- State 2 ends without a reward and state 3 succeeds.
private def verify (code : Nat) :=
  let dst := fun s bit => (code / 4^(2*s+bit)) % 4
  let p : Gamelib.AttemptPlan Nat := {
    goal := (· == 3)
    next := fun s => if s < 2 then some ⟨s,pair (dst s 0) (dst s 1)⟩ else none }
  let costs := p.completionCosts 0 4
  (List.range 4).all fun budget =>
    let actual := p.outcomes 0 budget 4
    let replay := fun (ticket : Nat) =>
      (List.range 4).foldl (fun (r : AttemptPlan.Record Nat) i =>
        if r.state ≥ 2 || r.spent + r.state > budget then r
        else ⟨dst r.state ((ticket / 2^i)%2),r.spent+r.state,r.attempts+1⟩)
        {state := 0}
    let runs := (List.range 16).map replay
    let mass := fun r => ((runs.count r : Nat) : Rat) / 16
    runs.all (fun r => actual.probability (· == r) == mass r) &&
      actual.entries.all (fun (r,_) => (p.stopReason budget 4 r).isSome &&
        r.spent ≤ budget && r.attempts ≤ 4 && runs.contains r) &&
      costs.chanceWithin budget == ((runs.countP fun r => r.state == 3 : Nat) : Rat) / 16

example : (List.range 256).all verify = true := by native_decide

private def risky : AttemptPolicy Bool where
  goal := id
  choose _ funds remaining :=
    if remaining == 1 && funds == 2 then some ⟨2,.certain true⟩
    else some ⟨1,⟨[(false,1),(true,1)],by decide⟩⟩

#guard risky.successChance false 2 1 == 1
#guard risky.successChance false 3 1 == 1/2
#guard risky.successChance false 3 2 == 1
#guard risky.successChance false 4 2 == 3/4
#guard risky.minimumBudget false 2 4 1 == some 3
#guard risky.minimumBudget false 2 2 1 == none
#guard risky.minimumBudget false 2 3 1 == some 3
#guard risky.minimumBudget false 0 0 0 == some 0
#guard risky.minimumBudget true 0 0 1 == some 0
#guard risky.stopReason 0 2 ⟨false,0,0⟩ == some (.insufficient 1)
#guard plan.toPolicy.successChance 0 4 3 == 1/2

-- Each policy has one choice for every combination of two remaining counts
-- and four possible balances. A free draw wins on one ticket. A paid draw
-- wins on both and costs two units, even on the final attempt.
private def verifyPolicy (mask : Nat) :=
  let p : AttemptPolicy Bool := {
    goal := id
    choose := fun _ funds remaining =>
      if mask.testBit (4*(remaining-1)+funds) then some ⟨2,.certain true⟩
      else some ⟨0,⟨[(true,1),(false,1)],by decide⟩⟩ }
  let simulate := fun budget (ticket : Nat) =>
    let rec go (r : AttemptPlan.Record Bool) : Nat → AttemptPlan.Record Bool
      | 0 => r
      | n+1 =>
        if r.state then r
        else if mask.testBit (4*n + (budget-r.spent)) then
          if r.spent+2 ≤ budget then ⟨true,r.spent+2,r.attempts+1⟩ else r
        else go ⟨ticket.testBit n,r.spent,r.attempts+1⟩ n
    go {state := false} 2
  let traces := (List.range 4).map fun b => (List.range 4).map (simulate b)
  let rates := traces.map fun runs => ((runs.countP (·.state) : Nat) : Rat) / 4
  (traces.zipIdx.all fun (runs,b) =>
    let out := p.outcomes false b 2
    runs.all fun r => out.probability (· == r) == (runs.count r : Rat) / 4) &&
    [0,1/4,1/2,3/4,1].all fun target =>
      p.minimumBudget false 2 3 target == rates.findIdx? (fun x => target ≤ x)

example : (List.range 256).all verifyPolicy = true := by native_decide

end GamelibTest.AttemptPlan
