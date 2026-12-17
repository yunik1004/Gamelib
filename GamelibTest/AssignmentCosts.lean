import Gamelib.Verification.Assignment.Limits
import Gamelib.Verification.Assignment.Optimization.Costs

namespace AssignmentCostsTest
open Gamelib.Assignment

private def lights : CountRule Bool := ⟨id,⟨1,2,by decide⟩⟩
private def price : CountCost Bool := ⟨lights,5,2⟩
private def budget : Limit Bool := ⟨.additive (fun lit => if lit then 3 else 1),6⟩

#guard lights.shortage [] == 1 && lights.excess [] == 0
#guard lights.accepts [true,false] && lights.accepts [true,true]
#guard lights.excess [true,true,false,true] == 1
#guard price.penalty [false] == 5
#guard price.penalty [true,true] == 0
#guard price.penalty [true,true,true,true] == 4
-- A free violation still fails the hard count rule.
#guard {price with shortage := 0}.penalty [] == 0 && !lights.accepts []
#guard {price with excess := 0}.penalty [true,true,true] == 0 && !lights.accepts [true,true,true]

#guard budget.accepts [] && budget.excess [] == 0
#guard budget.accepts [true,true] && budget.excess [true,true] == 0
#guard !budget.accepts [true,true,false] && budget.excess [true,true,false] == 1

#guard !countsPossible [lights] [] [[false],[false]]
#guard !countsPossible [lights] [true] [[true],[true]]
#guard countsPossible [lights] [true] [[false],[true,false]]
-- Both predicates can succeed separately, but a single slot cannot satisfy both.
#guard countsPossible [lights,{lights with test := (!·)}] [] [[false,true]]

example (xs : List Bool) : price.penalty xs = 0 ↔ lights.accepts xs :=
  price.penalty_eq_zero_iff xs (by decide) (by decide)

#guard
  let labels := List.replicate 100000 true
  let counts := Objective.counts (List.replicate 100000 price)
  let excess := Objective.overages (fun _ => budget) (fun _ => 2) labels
  budget.measure.score labels == 300000 &&
    budget.measure.bound [] (List.replicate 100000 [true,false]) == 100000 &&
    counts.score [] == 500000 && counts.bound [] [] == 500000 &&
    excess.score [true,true,false] == 200000 &&
    excess.bound [false,true,true] [] == 200000

end AssignmentCostsTest
