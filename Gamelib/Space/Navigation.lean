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

/-- A path of any finite length. A terminal state needs no further moves. -/
inductive PathTo {S : Type} (next : S → List S) : S → S → Prop where
  | here (s : S) : PathTo next s s
  | step {s t u : S} : t ∈ next s → PathTo next t u → PathTo next s u

namespace PathTo
variable {S : Type} {next : S → List S} {s t : S}

theorem stays (p : PathTo next s t) (P : S → Prop) (start : P s)
    (closed : ∀ x, P x → ∀ y ∈ next x, P y) : P t := by
  induction p with
  | here => exact start
  | step h _ ih => exact ih (closed _ start _ h)

end PathTo


namespace PathTo
variable {S : Type} {next : S → List S} {s t u : S}

/-- Extend a finite path by one legal move. -/
theorem snoc (p : PathTo next s t) (h : u ∈ next t) : PathTo next s u := by
  induction p with
  | here => exact .step h (.here _)
  | step e _ ih => exact .step e (ih h)

end PathTo

namespace Network
variable {N : Type} [DecidableEq N]

/-- Each new vertex consumes at least one entry of the finite search space. -/
theorem remaining_lt (nodes seen fresh : List N) {x : N}
    (hx : x ∈ nodes) (hn : x ∉ seen) (hf : x ∈ fresh) :
    (nodes.filter fun v => !(fresh ++ seen).contains v).length <
    (nodes.filter fun v => !seen.contains v).length := by
  let rest := nodes.filter fun v => !seen.contains v
  have mem : x ∈ rest := by simp [rest, hx, hn]
  have sub : (rest.filter fun v => !fresh.contains v).Sublist rest := List.filter_sublist
  have ne : (rest.filter fun v => !fresh.contains v) ≠ rest := by
    intro eq
    have : x ∈ rest.filter fun v => !fresh.contains v := eq.symm ▸ mem
    simp [hf] at this
  have lt := Nat.lt_of_le_of_ne sub.length_le (fun e => ne (sub.eq_of_length e))
  simpa [rest, List.filter_filter, Bool.and_comm] using lt

variable (g : Network N) (nodes : List N)
  (closed : ∀ a ∈ nodes, ∀ b ∈ g.neighbors a, b ∈ nodes)

include closed in
private theorem search_spec (start : N) (hs : start ∈ nodes)
    (targets seen frontier : List N) (depth fuel : Nat)
    (bound : (nodes.filter fun v => !seen.contains v).length ≤ fuel)
    (fresh : ∀ x ∈ frontier, x ∉ seen)
    (initial : start ∈ frontier ++ seen)
    (sound : ∀ x ∈ frontier ++ seen, PathTo g.neighbors start x)
    (expanded : ∀ x ∈ seen, ∀ y ∈ g.neighbors x, y ∈ frontier ++ seen)
    (dst : N) (pending : dst ∈ targets → dst ∉ seen) :
    dst ∈ (g.search targets seen frontier depth fuel).2 ↔
      dst ∈ targets ∧ ¬ PathTo g.neighbors start dst := by
  induction fuel generalizing targets seen frontier depth
  all_goals
    have finish (stop : frontier = [] ∨ (targets.filter (!frontier.contains ·)) = []) :
        dst ∈ targets.filter (!frontier.contains ·) ↔
          dst ∈ targets ∧ ¬ PathTo g.neighbors start dst := by
      simp only [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      constructor
      · rintro ⟨h, miss⟩
        refine ⟨h, fun p => ?_⟩
        rcases stop with e | e
        · subst frontier
          simp only [List.nil_append] at initial expanded
          exact pending h (p.stays (· ∈ seen) initial expanded)
        · have : dst ∈ targets.filter (!frontier.contains ·) := by simp [h, miss]
          rw [e] at this; contradiction
      · rintro ⟨h, no⟩
        exact ⟨h, fun m => no (sound dst (List.mem_append_left _ m))⟩
    have dec (h : frontier ≠ []) :
        (nodes.filter fun v => !(frontier ++ seen).contains v).length <
        (nodes.filter fun v => !seen.contains v).length := by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
      exact remaining_lt nodes seen frontier
        ((sound x (List.mem_append_left _ hx)).stays (· ∈ nodes) hs closed) (fresh x hx) hx
    rw [search]
  case zero =>
    apply finish
    left
    by_cases h : frontier = []
    · exact h
    · have := dec h
      omega
  case succ n ih =>
    split
    · rename_i h
      simp only [Bool.or_eq_true, List.isEmpty_iff] at h
      exact finish h.symm
    · rename_i h
      have nz : frontier ≠ [] := by intro e; simp [e] at h
      have lt := dec nz
      let visited := frontier ++ seen
      let next := ((frontier.flatMap g.neighbors).filter (!visited.contains ·)).eraseDups
      have step (x : N) : x ∈ next ↔ (∃ a ∈ frontier, x ∈ g.neighbors a) ∧ x ∉ visited := by
        simp [next]
      have ok : ∀ x ∈ next ++ visited, PathTo g.neighbors start x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a,ha,e⟩ := ((step x).mp hx).1
          exact (sound a (List.mem_append_left _ ha)).snoc e
        · exact sound x hx
      have done : ∀ x ∈ visited, ∀ y ∈ g.neighbors x, y ∈ next ++ visited := by
        intro x hx y hy
        by_cases hyv : y ∈ visited
        · exact List.mem_append_right _ hyv
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ ((step y).mpr ⟨⟨x,hx,hy⟩,hyv⟩)
        · exact absurd (expanded x hx y hy) hyv
      have hp : dst ∈ targets.filter (!frontier.contains ·) → dst ∉ visited := by
        simp [visited]
        exact fun h miss => ⟨miss,pending h⟩
      rw [ih _ visited next _ (by unfold visited; omega) (fun x hx => ((step x).mp hx).2)
        (List.mem_append_right _ initial) ok done hp]
      simp only [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
        ⟨⟨h.1,fun m => h.2 (sound dst (List.mem_append_left _ m))⟩,h.2⟩⟩

include closed in
/-- On a closed finite network, one expansion per listed node suffices for every target. -/
theorem mem_unreachable (start : N) (hs : start ∈ nodes) (targets : List N) (dst : N) :
    dst ∈ g.unreachable start targets nodes.length ↔
      dst ∈ targets ∧ ¬ PathTo g.neighbors start dst := by
  exact g.search_spec nodes closed start hs targets [] [start] 0 nodes.length
    (List.length_filter_le _ _) (by simp) (by simp)
    (by simp; exact .here _) (by simp) dst (by simp)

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
