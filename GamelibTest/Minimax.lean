import Gamelib.Core.Probability.Expectation
import Gamelib.Simulation.Policy

open Gamelib
namespace MinimaxTest

-- A raid pays immediately but invites a counterattack with random damage.
private def raid : Gamelib.Process Nat Bool where
  actions := [false,true]
  step
    | 0, false => some (.certain (2,1))
    | 0, true => some (.certain (1,3))
    | 1, false => some (.certain (2,1))
    | 1, true => some ⟨[((2,-2),1),((2,-6),3)],by decide⟩
    | _, _ => none

def result (depth : Nat) (discount : Rat := 1) :=
  (raid.minimax (· != 1) [0,1,2] depth discount).toOption.bind (·.get? 0)
#guard result 0 == some ⟨none,0⟩
#guard result 1 == some ⟨some true,3⟩
#guard result 2 == some ⟨some false,1⟩
#guard result 2 (2/5) == some ⟨some false,1⟩
#guard result 2 (1/5) == some ⟨some true,2⟩
#guard (raid.minimax (· != 1) [0,1,2] 1).toOption.bind (·.get? 1) == some ⟨some true,-5⟩
#guard (raid.optimize [0,1,2] 2).toOption.bind (·.get? 0) == some ⟨some true,4⟩
#guard match raid.minimax (· != 1) [0,1] 1 with
  | .error 2 => true
  | _ => false

private def cycle : Gamelib.Process Bool Bool where
  actions := [true,false]
  step s _ := some (.certain (!s,1))
  terminal _ := 7
#guard (cycle.minimax id [true,false] 10000).toOption.bind (·.get? false) ==
  some ⟨some true,10007⟩

-- Enumerate all two-by-two payoff tables with entries in {-1,0,1}.
-- State 0 chooses the row. States 1 and 2 let the opponent choose a column.
private def agrees (a b c d : Rat) : Bool :=
  let game : Gamelib.Process Nat Bool := {
    actions := [false,true]
    step := fun s right => match s with
      | 0 => some (.certain (if right then 2 else 1,0))
      | 1 => some (.certain (3,if right then b else a))
      | 2 => some (.certain (3,if right then d else c))
      | _ => none }
  let left := min a b
  let right := min c d
  (game.minimax (· == 0) [0,1,2,3] 2).toOption.bind (·.get? 0) ==
    some ⟨some (decide (left < right)),max left right⟩

#guard
  let xs : List Rat := [-1,0,1]
  xs.all fun a => xs.all fun b => xs.all fun c => xs.all fun d => agrees a b c d

end MinimaxTest
