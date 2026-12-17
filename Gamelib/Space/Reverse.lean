import Gamelib.Core.Grouping.Hashed
import Gamelib.Space.Network
import Std.Data.HashSet

/-! Search backwards from several goals to find nodes with no path to any goal. -/

namespace Gamelib.Network

variable {S : Type} [DecidableEq S] [Hashable S] (g : Network S) (nodes goals : List S)

private def backwards : Network (Option S) :=
  let incoming := groupValuesByKey Prod.fst Prod.snd
    (nodes.flatMap fun x => (g.neighbors x).map fun y => (y,x))
  let domain := Std.HashSet.ofList nodes
  ⟨fun
    | none => (goals.filter domain.contains).map some
    | some y => (incoming.getD y []).map some⟩

/-- Keep nodes with no path to a listed goal, in input order and with duplicates.
Only listed nodes participate in the search. A node that is itself a goal needs
no moves. One reverse search starts from all listed goals. -/
def cannotReach : List S :=
  ((g.backwards nodes goals).unreachableIndexed none (nodes.map some)
    (nodes.length + 1)).filterMap id

private theorem from_source (x : S) :
    some x ∈ (g.backwards nodes goals).neighbors none ↔ x ∈ goals ∧ x ∈ nodes := by
  simp [backwards]

private theorem from_node (x y : S) :
    some x ∈ (g.backwards nodes goals).neighbors (some y) ↔
      x ∈ nodes ∧ y ∈ g.neighbors x := by
  simp [backwards, groupValuesByKey_lookup, List.mem_map, List.mem_flatMap]
  grind

private theorem backwards_closed (x : Option S) (_ : x ∈ none :: nodes.map some)
    (y : Option S) (h : y ∈ (g.backwards nodes goals).neighbors x) :
    y ∈ none :: nodes.map some := by
  cases y with
  | none => simp
  | some y =>
    simp only [List.mem_cons, List.mem_map, Option.some.injEq, exists_eq_right]
    cases x with
    | none => exact .inr ((g.from_source nodes goals y).mp h).2
    | some x => exact .inr ((g.from_node nodes goals y x).mp h).1

private theorem forwards (s : S)
    (path : PathTo (g.backwards nodes goals).neighbors none (some s)) :
    ∃ t ∈ goals, PathTo g.neighbors s t := by
  apply path.stays (fun
    | none => True
    | some x => ∃ t ∈ goals, PathTo g.neighbors x t) trivial
  intro x hx y h
  cases y with
  | none => trivial
  | some y =>
    cases x with
    | none => exact ⟨y, ((g.from_source nodes goals y).mp h).1, .here _⟩
    | some x =>
      obtain ⟨t, ht, p⟩ := hx
      exact ⟨t, ht, .step ((g.from_node nodes goals y x).mp h).2 p⟩

private theorem reverse_path (closed : ∀ x ∈ nodes, ∀ y ∈ g.neighbors x, y ∈ nodes)
    {s t : S} (hs : s ∈ nodes) (ht : t ∈ goals) (path : PathTo g.neighbors s t) :
    PathTo (g.backwards nodes goals).neighbors none (some s) := by
  induction path with
  | here x => exact .step ((g.from_source nodes goals x).mpr ⟨ht,hs⟩) (.here _)
  | step h _ ih =>
    exact (ih (closed _ hs _ h) ht).snoc ((g.from_node nodes goals _ _).mpr ⟨hs,h⟩)

/-- On a closed list of nodes the search checks paths of every finite length.
Goals outside the list cannot be reached from any listed node. -/
theorem mem_cannotReach (closed : ∀ x ∈ nodes, ∀ y ∈ g.neighbors x, y ∈ nodes)
    (goals : List S) (s : S) :
    s ∈ g.cannotReach nodes goals ↔ s ∈ nodes ∧ ¬ ∃ t ∈ goals, PathTo g.neighbors s t := by
  have h := (g.backwards nodes goals).mem_unreachable (none :: nodes.map some)
    (g.backwards_closed nodes goals) none (by simp) (nodes.map some) (some s)
  simp [cannotReach, List.mem_filterMap, -not_exists] at h ⊢
  rw [h]
  exact ⟨fun ⟨hs,hn⟩ => ⟨hs, fun ⟨_,ht,p⟩ => hn (g.reverse_path nodes goals closed hs ht p)⟩,
    fun ⟨hs,hn⟩ => ⟨hs, fun p => hn (g.forwards nodes goals s p)⟩⟩

end Gamelib.Network
