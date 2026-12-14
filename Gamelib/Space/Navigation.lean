import Gamelib.Logic.Ranking
import Gamelib.Core.Structure
namespace Gamelib

/-- An adjacency function can close over the current world or UI state. -/
structure Network (Node : Type) where
  neighbors : Node → List Node

namespace Network
variable {N : Type} [DecidableEq N] (g : Network N)

/-- Search one frontier per depth. Keep the original order and multiplicity of missed targets. -/
private def search (targets seen frontier : List N) (depth : Nat) : Nat → Nat × List N
  | 0 => (depth, targets.filter (!frontier.contains ·))
  | fuel+1 =>
    let pending := targets.filter (!frontier.contains ·)
    if pending.isEmpty || frontier.isEmpty then (depth, pending)
    else
      let visited := frontier ++ seen
      let next := ((frontier.flatMap g.neighbors).filter (!visited.contains ·)).eraseDups
      search pending visited next (depth+1) fuel

/-- Shortest path length in edges, including paths of exactly the supplied limit. -/
def distance (src dst : N) (limit : Nat) : Option Nat :=
  let (depth, pending) := g.search [dst] [] [src] 0 limit
  if pending.isEmpty then some depth else none

theorem zero (src dst : N) : g.distance src dst 0 = some 0 ↔ src = dst := by
  by_cases h : src = dst
  · subst dst; simp [distance, search]
  · simp [distance, search, h, Ne.symm h]

def unreachable (start : N) (targets : List N) (limit : Nat) :=
  (g.search targets [] [start] 0 limit).2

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

/-- All declared edges. Check determinism before using this graph to reason about step. -/
def network : Network S := ⟨fun s => (edges.filter (·.source == s)).map Edge.target⟩

def step [DecidableEq A] (s : S) (a : A) : Option S :=
  (edges.find? fun e => e.source == s && e.action == a).map Edge.target

def deterministic [DecidableEq A] : Bool :=
  (edges.map (fun e => (e.source,e.action))).Nodup
end Transitions
end Gamelib
