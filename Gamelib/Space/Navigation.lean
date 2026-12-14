import Gamelib.Logic.Ranking
import Gamelib.Core.Structure
namespace Gamelib

/-- An adjacency function can close over the current world or UI state. -/
structure Network (Node : Type) where
  neighbors : Node → List Node

namespace Network
variable {N : Type} [DecidableEq N] (g : Network N)

private def search (goal : N) (seen frontier : List N) (depth : Nat) : Nat → Option Nat
  | 0 => if frontier.contains goal then some depth else none
  | fuel+1 =>
    if frontier.contains goal then some depth
    else if frontier.isEmpty then none
    else
      let visited := frontier ++ seen
      let next := ((frontier.flatMap g.neighbors).filter fun n => !visited.contains n).eraseDups
      search goal visited next (depth+1) fuel

def distance (src dst : N) (limit : Nat) : Option Nat :=
  g.search dst [] [src] 0 limit

theorem zero (src dst : N) : g.distance src dst 0 = some 0 ↔ src = dst := by
  simp [distance,search,eq_comm]

def unreachable (start : N) (targets : List N) (limit : Nat) :=
  targets.filter fun n => (g.distance start n limit).isNone

end Network

structure Stimulus (Node : Type) where
  id : String
  origin : Node
  radius : Nat
  deriving Repr

def perceive {N : Type} [DecidableEq N] (g : Network N) (atNode : N)
    (signals : List (Stimulus N)) : Option (Stimulus N) :=
  let reached := signals.filterMap fun s =>
    (g.distance s.origin atNode s.radius).map fun d => (d,s)
  ((reached.mergeSort (preferBy [ascending Prod.fst,ascending (fun x => x.2.id)])).head?).map Prod.snd

structure Memory (Value : Type) where
  value : Value
  expires : Nat

def Memory.recall {V : Type} (m : Memory V) (now : Nat) : Option V :=
  if now < m.expires then some m.value else none

/-- Conditions shared by narrative choices, unlocks and interface controls. -/
structure Gate (Fact : Type) where
  required : List Fact := []
  forbidden : List Fact := []
  alternatives : List (List Fact) := []

def Gate.opened {F : Type} [DecidableEq F] (g : Gate F) (known : List F) : Bool :=
  g.required.all known.contains && !g.forbidden.any known.contains &&
  (g.alternatives.isEmpty || g.alternatives.any (fun path => path.all known.contains))

structure Edge (State Action : Type) where
  source : State
  action : Action
  target : State

abbrev Transitions (S A : Type) := List (Edge S A)
namespace Transitions
variable {S A : Type} [DecidableEq S] (edges : Transitions S A)

def network : Network S := ⟨fun s => (edges.filter (·.source == s)).map Edge.target⟩

def step [DecidableEq A] (s : S) (a : A) : Option S :=
  (edges.find? fun e => e.source == s && e.action == a).map Edge.target

def deterministic [DecidableEq A] : Bool :=
  (edges.map (fun e => (e.source,e.action))).Nodup
end Transitions
end Gamelib
