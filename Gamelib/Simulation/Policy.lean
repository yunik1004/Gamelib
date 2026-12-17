import Gamelib.Core.Distribution
import Std.Data.HashMap
import Gamelib.Simulation.Dynamics.Basic
import Gamelib.Simulation.Policy.Value

namespace Gamelib

/-- One choice yields an immediate reward and a successor. Return none for disabled actions. -/
structure Process (S A : Type) where
  actions : List A
  step : S → A → Option (Distribution (S × Rat))
  terminal : S → Rat := fun _ => 0

namespace Process
variable {S A : Type} [BEq S] [Hashable S] (p : Process S A)

abbrev Values (S A : Type) [BEq S] [Hashable S] := Std.HashMap S (PolicyValue A)

/-- Finite-horizon expectiminimax for a turn-based zero-sum game. Rewards and
terminal values use the maximizing player's perspective. At each state the
controlling player chooses before chance resolves the outcome. Ties keep the
first enabled action. At horizon zero or without a move, use the terminal value.
A positive horizon reports the first missing positive-mass target. -/
def minimax (maximize : S → Bool) (states : List S) (horizon : Nat) (discount : Rat := 1) :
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
          if best.all (fun b => if maximize s then b.value < v else v < b.value) then best := some ⟨some a,v⟩
      next := next.insert s (best.getD ⟨none,p.terminal s⟩)
    values := next
  return values

/-- Backward induction on a finite state space. Report the first missing positive-mass target. -/
def optimize (states : List S) (horizon : Nat) (discount : Rat := 1) :
    Except S (Values S A) :=
  p.minimax (fun _ => true) states horizon discount

theorem minimax_all_max (states : List S) (horizon : Nat) (discount : Rat) :
    p.minimax (fun _ => true) states horizon discount = p.optimize states horizon discount := rfl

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
