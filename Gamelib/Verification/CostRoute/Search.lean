import Gamelib.Verification.CostRoute.Certificate
import Std.Data.TreeMap

/-! Find minimum-cost routes with a limit on non-goal expansions. -/

namespace Gamelib.System
variable {S A E : Type} (m : System S A E) (cost : S → A → Change S E → Nat)

variable (actions : List A) (choices : S → List A) (goal : S → Bool)

variable [DecidableEq S] [Hashable S]

-- Order equal costs by discovery. Keep one queue entry per pending state.
private def propose (limit : Nat) : CostRoute A × Std.HashMap S Nat := Id.run do
  let mut dist : Std.HashMap S Nat := (∅ : Std.HashMap S Nat).insert m.initial 0
  let mut queue : Std.TreeMap (Nat × Nat) (S × List A)
      (fun x y => (compare x.1 y.1).then (compare x.2 y.2)) := ∅
  queue := queue.insert (0,0) (m.initial,[])
  let mut serial := 0
  let mut pending : Std.HashMap S (Nat × Nat) := ∅
  for expanded in [:limit+1] do
    let some (key,(s,path)) := queue.minEntry? | break
    queue := queue.erase key
    let d := key.1
    pending := pending.erase s
    if goal s then return (.found d path.reverse,dist)
    if expanded == limit then return (.cutoff d,dist)
    for a in choices s do
      let some c := m.step s a | continue
      let price := d + cost s a c
      if dist[c.state]?.any (· ≤ price) then continue
      dist := dist.insert c.state price
      serial := serial + 1
      if let some old := pending[c.state]? then queue := queue.erase old
      pending := pending.insert c.state (price,serial)
      queue := queue.insert (price,serial) (c.state,a::path)
  return (.unreachable,dist)

variable [DecidableEq A]

/-- Dijkstra search over state-dependent choices. The limit counts non-goal expansions. -/
def cheapestBy (limit : Nat) : CostRoute A :=
  let (result,dist) := m.propose cost choices goal limit
  if m.checkCostBy cost choices goal dist result then result else .invalidCertificate

theorem cheapestBy_sound (limit : Nat) :
    CostRoute.Spec (m.PricedBy cost choices goal) (m.cheapestBy cost choices goal limit) := by
  unfold cheapestBy
  dsimp only
  split
  · exact m.checkCostBy_sound cost choices goal (by assumption)
  · trivial

/-- Dijkstra search with a limit on expanded non-goal states. A cutoff supplies
a lower bound, including when the initial state has not yet been expanded. -/
def cheapest (limit : Nat) : CostRoute A :=
  m.cheapestBy cost (fun _ => actions) goal limit

theorem cheapest_sound (limit : Nat) :
    m.CostSpec cost actions goal (m.cheapest cost actions goal limit) := by

  exact (m.costSpec_iff cost actions goal _).mpr
    ((m.cheapestBy_sound cost (fun _ => actions) goal limit).transfer
      (m.pricedBy_fixed cost actions goal))

end Gamelib.System
