import Gamelib.Presentation.Hierarchy.Bindings
import Gamelib.Presentation.Selection.Model

/-! Compare the source entries at requested paths and list omitted instances. -/

namespace Gamelib.AssetPlan

variable {I S D : Type} [DecidableEq S] [DecidableEq I] [DecidableEq D]

variable (old : Hierarchy I S D)

/-- Keep each request whose resolved source differs, in request order.
Two unresolved lookups agree. Repeated requests can produce repeated changes. -/
def Hierarchy.changes (paths : List (List S)) (next : Hierarchy I S D) :=
  paths.filter fun p => old.source p != next.source p

theorem Hierarchy.mem_changes {paths : List (List S)} {next : Hierarchy I S D} {p : List S} :
    p ∈ old.changes paths next ↔ p ∈ paths ∧ old.source p ≠ next.source p := by
  simp [Hierarchy.changes]

theorem Hierarchy.changes_eq_nil_iff (paths : List (List S)) (next : Hierarchy I S D) :
    old.changes paths next = [] ↔ ∀ p ∈ paths, old.source p = next.source p := by
  simp [Hierarchy.changes,List.filter_eq_nil_iff]

theorem Hierarchy.changes_append (xs ys : List (List S)) (next : Hierarchy I S D) :
    old.changes (xs ++ ys) next = old.changes xs next ++ old.changes ys next := by
  simp [Hierarchy.changes]

/-- List old instance paths absent from the target, in old assembly order. -/
def Hierarchy.removals (paths : List (List S)) :=
  (old.map (·.asset.id)).filter fun p => !paths.contains p

omit [DecidableEq I] [DecidableEq D] in
theorem Hierarchy.mem_removals {paths : List (List S)} {p : List S} :
    p ∈ old.removals paths ↔ (∃ part ∈ old, part.asset.id = p) ∧ p ∉ paths := by
  simp [Hierarchy.removals]

/-- Keep a candidate exactly when it matches the full source at this path. -/
def Hierarchy.retains (p : List S) (a : Asset I D) := old.source p == some a

/-- Compare a list of resolved bindings without requiring a catalog or a plan. -/
theorem Hierarchy.missed_eq_changes {paths : List (List S)} {next : Hierarchy I S D}
    {bs : List (List S × Asset I D)} (resolved : next.resolveSources paths = ([],bs)) :
    missed old.retains bs = old.changes paths next := by
  obtain ⟨keys,all⟩ := (next.resolveSources_eq_iff paths bs).mp resolved
  unfold missed Hierarchy.changes
  rw [← keys,List.filter_map]
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  intro b m
  simp [Hierarchy.retains,all b m,bne]

end Gamelib.AssetPlan
