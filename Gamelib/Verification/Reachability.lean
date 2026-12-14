import Std.Data.HashMap
import Gamelib.Simulation.Dynamics

namespace Gamelib

/-- Store one reversed shortest path per state. Paths share their tails. -/
structure Reachability (S A : Type) [BEq S] [Hashable S] where
  paths : Std.HashMap S (List A)
  complete : Bool

namespace System
variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)

private def search (actions : List A) (limit : Nat) (goal : S → Bool) :
    Reachability S A × Option (List A) := Id.run do
  let mut paths : Std.HashMap S (List A) := ∅
  paths := paths.insert m.initial []
  if goal m.initial then return (⟨paths,false⟩,some [])
  let mut layer := #[m.initial]
  for depth in [:limit+1] do
    let mut next := #[]
    for s in layer do
      let path := paths.getD s []
      for a in actions do
        if let some change := m.step s a then
          unless paths.contains change.state do
            if depth == limit then return (⟨paths,false⟩,none)
            if goal change.state then return (⟨paths,false⟩,some (a::path).reverse)
            paths := paths.insert change.state (a::path)
            next := next.push change.state
    if next.isEmpty then break
    layer := next
  return (⟨paths,true⟩,none)

/-- Expand each state once. A complete result is closed under the supplied actions. -/
def explore (actions : List A) (limit : Nat) : Reachability S A :=
  (m.search actions limit (fun _ => false)).1

/-- Stop at the first matching state in breadth-first order. -/
def routeTo (actions : List A) (limit : Nat) (goal : S → Bool) :=
  (m.search actions limit goal).2

end System

namespace Reachability
variable {S A : Type} [BEq S] [Hashable S] (r : Reachability S A)

def route (target : S) := (r.paths.get? target).map List.reverse

def violations (rule : Check S) :=
  r.paths.toList.filterMap fun (s,rev) =>
    if rule.test s then none else some (s,rev.reverse)

end Reachability
end Gamelib
