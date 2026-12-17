import Gamelib.Core.Foundation.Checks
import Gamelib.Simulation.Dynamics.Basic
import Std.Data.HashMap

/-! Explore a bounded state space in breadth-first order. -/

namespace Gamelib

/-- Store one reversed shortest path per state. Paths share their tails. -/
structure Reachability (S A : Type) [BEq S] [Hashable S] where
  paths : Std.HashMap S (List A)
  complete : Bool

namespace System
variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)

namespace Internal

structure SearchResult (S A : Type) [BEq S] [Hashable S] where
  reached : Reachability S A
  path : Option (List A)
  depth : Std.HashMap S Nat

def search (recordDepth : Bool) (actions : S → List A) (limit : Nat) (goal : S → Bool) :
    SearchResult S A := Id.run do
  let mut paths : Std.HashMap S (List A) := ∅
  paths := paths.insert m.initial []
  let mut levels : Std.HashMap S Nat := ∅
  if recordDepth then levels := levels.insert m.initial 0
  if goal m.initial then return ⟨⟨paths,false⟩,some [],levels⟩
  let mut layer := #[m.initial]
  for depth in [:limit+1] do
    let mut next := #[]
    for s in layer do
      let path := paths.getD s []
      for a in actions s do
        if let some change := m.step s a then
          unless paths.contains change.state do
            if depth == limit then return ⟨⟨paths,false⟩,none,levels⟩
            if goal change.state then return ⟨⟨paths,false⟩,some (a::path).reverse,levels⟩
            if recordDepth then levels := levels.insert change.state (depth+1)
            paths := paths.insert change.state (a::path)
            next := next.push change.state
    if next.isEmpty then break
    layer := next
  return ⟨⟨paths,true⟩,none,levels⟩

end Internal

/-- Explore using the choices available at each visited state. -/
def exploreBy (actions : S → List A) (limit : Nat) : Reachability S A :=
  (Internal.search m false actions limit (fun _ => false)).reached

/-- Return a shortest candidate in input order. A missing candidate says
nothing about paths beyond the limit. -/
def routeToBy (actions : S → List A) (limit : Nat) (goal : S → Bool) :=
  (Internal.search m false actions limit goal).path

/-- Expand each state once. A complete result is closed under the supplied actions. -/
def explore (actions : List A) (limit : Nat) : Reachability S A :=
  m.exploreBy (fun _ => actions) limit

/-- Keep the discovery depths used by distance certificate checks alongside the paths. -/
def exploreDepthsBy (actions : S → List A) (limit : Nat) : Reachability S A × Std.HashMap S Nat :=
  let result := Internal.search m true actions limit (fun _ => false)
  (result.reached,result.depth)

/-- Record discovery depths with the same choices at every state. -/
def exploreDepths (actions : List A) (limit : Nat) : Reachability S A × Std.HashMap S Nat :=
  m.exploreDepthsBy (fun _ => actions) limit

/-- Stop at the first matching state in breadth-first order. -/
def routeTo (actions : List A) (limit : Nat) (goal : S → Bool) :=
  m.routeToBy (fun _ => actions) limit goal

end System

namespace Reachability
variable {S A : Type} [BEq S] [Hashable S] (r : Reachability S A)

def route (target : S) := (r.paths.get? target).map List.reverse

def violations (rule : Check S) :=
  r.paths.toList.filterMap fun (s,rev) =>
    if rule.test s then none else some (s,rev.reverse)

end Reachability
end Gamelib
