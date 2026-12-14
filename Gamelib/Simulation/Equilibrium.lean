import Gamelib.Core.Linear
import Gamelib.Simulation.Strategy

namespace Gamelib.Contest
variable {A B : Type}

/-- All k-element selections in input order. -/
private def choose : Nat → List A → List (List A)
  | 0,_ => [[]]
  | _+1,[] => []
  | n+1,a::rest => (choose n rest).map (a :: ·) ++ choose (n+1) rest

/-- Solve for positive weights on the support making all named replies indifferent. -/
private def mixture (support : List A) (replies : List B) (score : A → B → Rat) :
    Option (Distribution A) := do
  let b::tail := replies | none
  let rows := tail.toArray.map fun t =>
    (support.toArray.map fun a => score a t - score a b).push 0
  let values ← Linear.solve (rows.push ((Array.replicate support.length 1).push 1))
  let ps := values.toList.map fun row => row[0]!
  guard (ps.all (· > 0))
  let denominator := ps.foldl (fun n p => Nat.lcm n p.den) 1
  let entries := support.zipWith (fun a p => (a,p.num.toNat * (denominator / p.den))) ps
  if h : 0 < (entries.map Prod.snd).sum then return ⟨entries,h⟩ else none

private def vertices [DecidableEq A] (own : List A) (other : List B)
    (score : A → B → Rat) : List (Distribution A × List B) := Id.run do
  let mut result := #[]
  for k in [1:min own.length other.length + 1] do
    for support in choose k own do
      for replies in choose k other do
        let some d := mixture support replies score | continue
        if result.any (fun (x,_) => x.entries == d.entries) then continue
        let some first := replies.head? | continue
        let value := fun b => d.expectation (fun a => score a b)
        let best := value first
        if other.any (fun b => best < value b) then continue
        result := result.push (d,other.filter fun b => value b == best)
  return result.toList

variable [DecidableEq A] [DecidableEq B] (g : Contest A B)

/-- Enumerate pairs of best-response vertices, including pure profiles.
The two supports can have different sizes. Degenerate games can also have continua
of equilibria between vertices. Search cost grows exponentially in the action counts. -/
def equilibria : List (Distribution A × Distribution B) :=
  let rows := g.rows.eraseDups
  let cols := g.columns.eraseDups
  let xs := vertices rows cols fun a b => (g.payoff a b).2
  let ys := vertices cols rows fun b a => (g.payoff a b).1
  let pairs := xs.flatMap fun (x,bs) => ys.filterMap fun (y,as) =>
    if supported as x && supported bs y then some (x,y) else none
  pairs.filter fun (x,y) => g.nash x y

theorem equilibria_sound {x : Distribution A} {y : Distribution B}
    (h : (x,y) ∈ g.equilibria) : g.nash x y :=
  (List.mem_filter.mp h).2

/-- Require both equilibrium and the specified bound on the utility difference. -/
def balancedNash (x : Distribution A) (y : Distribution B) (tolerance : Rat) :=
  g.nash x y && g.balanced x y tolerance

theorem balancedNash_iff (x : Distribution A) (y : Distribution B) (tolerance : Rat) :
    g.balancedNash x y tolerance ↔ g.nash x y ∧ g.balanced x y tolerance := by
  simp [balancedNash]

end Gamelib.Contest
