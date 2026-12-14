import Std.Data.HashMap
import Gamelib.Core.Probability
import Gamelib.Simulation.Dynamics

namespace Gamelib

/-- One choice yields an immediate reward and a successor. Return none for disabled actions. -/
structure Process (S A : Type) where
  actions : List A
  step : S → A → Option (Distribution (S × Rat))
  terminal : S → Rat := fun _ => 0

structure PolicyValue (A : Type) where
  choice : Option A
  value : Rat
  deriving Repr, DecidableEq

namespace Process
variable {S A : Type} [BEq S] [Hashable S] (p : Process S A)

abbrev Values (S A : Type) [BEq S] [Hashable S] := Std.HashMap S (PolicyValue A)

/-- Backward induction on a finite state space. Report the first missing positive-mass target. -/
def optimize (states : List S) (horizon : Nat) (discount : Rat := 1) :
    Except S (Values S A) := do
  let mut values : Values S A := ∅
  for s in states do values := values.insert s ⟨none,p.terminal s⟩
  for _ in [:horizon] do
    let mut next : Values S A := ∅
    for s in states do
      let mut best : Option (PolicyValue A) := none
      for a in p.actions do
        if let some outcomes := p.step s a then
          for ((t,_),w) in outcomes.entries do
            if w > 0 && !values.contains t then throw t
          let v := outcomes.expectation fun (t,r) =>
            r + discount * (values.getD t ⟨none,0⟩).value
          if best.all (·.value < v) then best := some ⟨some a,v⟩
      next := next.insert s (best.getD ⟨none,p.terminal s⟩)
    values := next
  return values

end Process

namespace System
variable {S A : Type} (m : System S A Int)

/-- Replay a deterministic policy and record the opening balance and every settlement. -/
def balances (choose : S → Option A) (cash : Int) (ticks : Nat) :
    Except (Nat × S × A) (S × Array Int) := do
  let mut s := m.initial
  let mut balance := cash
  let mut history := #[cash]
  for i in [:ticks] do
    let some a := choose s | break
    let some result := m.step s a | throw (i,s,a)
    s := result.state
    for change in result.signals do
      balance := balance + change
      history := history.push balance
  return (s,history)
end System
end Gamelib

namespace Gamelib

/-- Report levels whose clear probability falls outside an inclusive target band. -/
def difficultyViolations {L : Type} (levels : List (L × Distribution Bool))
    (target : L → Rat × Rat) :=
  levels.filterMap fun (level,outcomes) =>
    let p := outcomes.probability id
    let (lo,hi) := target level
    if lo ≤ p ∧ p ≤ hi then none else some (level,p)

end Gamelib
