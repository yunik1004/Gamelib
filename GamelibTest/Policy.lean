import Gamelib.Core.Probability.Expectation
import Gamelib.Simulation.Policy

namespace GamelibTest.Policy
open Gamelib

private def investment : Gamelib.Process Bool Bool where
  actions := [false,true]
  step ready invest :=
    if ready then some (.certain (true,4))
    else if invest then some ⟨[((true,0),1),((false,0),1)],by decide⟩
    else some (.certain (false,1))

private def best (ticks : Nat) (discount : Rat := 1) :=
  (investment.optimize [false,true] ticks discount).toOption.bind (·.get? false)
#guard best 0 == some ⟨none,0⟩
#guard best 1 == some ⟨some false,1⟩
#guard best 2 == some ⟨some true,5/2⟩
#guard best 2 (1/2) == some ⟨some false,3/2⟩
#guard (investment.optimize [false] 1).toOption.isNone
#guard difficultyViolations [(1,.certain true),(2,.percent [(true,30),(false,70)])]
  (fun _ => (1/2,1)) == [(2,3/10)]

private def income : Gamelib.System Nat Bool Int :=
  ⟨0,fun s enabled => if enabled then some ⟨s+1,[-2,3]⟩ else none⟩
#guard (income.balances (fun _ => some true) 2 10000).toOption.any fun (s,xs) =>
  s == 10000 && xs.size == 20001 && xs.back? == some 10002 && xs[1]? == some 0
#guard (income.balances (fun _ => some false) 2 10).toOption.isNone

end GamelibTest.Policy
