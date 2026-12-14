import Gamelib.Verification.Allocation

namespace Gamelib.Transitions
variable {S A : Type} [DecidableEq S] [DecidableEq A] (edges : Transitions S A)

/-- Apply the first-match rule before searching the graph. -/
def effective : Network S :=
  ⟨fun s => ((edges.filter (·.source == s)).map Edge.action).eraseDups.filterMap (edges.step s)⟩

theorem mem_effective (s t : S) :
    t ∈ edges.effective.neighbors s ↔ ∃ a, edges.step s a = some t := by
  simp only [effective, List.mem_filterMap, List.mem_eraseDups, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, ha⟩
    unfold step at ha
    cases h : edges.find? (fun e => e.source == s && e.action == a) with
    | none => simp [h] at ha
    | some e =>
      have ok := List.find?_some h
      simp at ok
      exact ⟨e, ⟨List.mem_of_find?_eq_some h, by simp [ok.1]⟩, ok.2⟩

structure Audit (S A : Type) where
  collisions : List (S × A)
  undeclared : List S
  unreachable : List S
  stranded : List S
  deriving Repr, DecidableEq

/-- Explore declared and referenced states. Report reachable states without a path to any goal. -/
def audit (states : List S) (start : S) (goals : List S) : Audit S A :=
  let keys := edges.map fun e => (e.source, e.action)
  let nodes := (start :: goals ++ edges.flatMap (fun e => [e.source,e.target]) ++ states).eraseDups
  let net := edges.effective
  let missed := net.unreachable start nodes nodes.length
  let layers := layersTo nodes net.neighbors goals nodes.length
  let escapable := layers.getLast?.getD []
  { collisions := keys.eraseDups.filter fun k => keys.count k > 1
    undeclared := nodes.filter (!states.contains ·)
    unreachable := states.eraseDups.filter missed.contains
    stranded := nodes.filter fun s => !missed.contains s && !escapable.contains s }

end Gamelib.Transitions
