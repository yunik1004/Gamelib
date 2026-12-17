import Gamelib.Presentation.Assembly.Quotas
import Gamelib.Presentation.Hierarchy.Audit
import Gamelib.Presentation.Selection.Basic

/-! Select a complete hierarchy and check groups of mounted source assets. -/

namespace Gamelib.AssetPlan

inductive TreeResult (I S D : Type) where
  | missingPath (path : List S)
  | duplicateIds
  | duplicatePaths
  | conflict (paths : List (List S))
  | built (parts : Hierarchy I S D)
  deriving Repr

variable {I S D : Type} [DecidableEq S]

namespace Hierarchy
variable {R : Type} (parts : Hierarchy I S D)

variable [DecidableEq I] (test : R → Asset I D → Bool)
    (groups : List (MountGroup (List S) S R))

/-- Test source assets while reporting paths of individual instances.
An asset quota counts a shared catalog ID once across all matching paths. -/
def auditSourceGroups :=
  Assembly.auditGroupsBy parts (fun r a => test r a.content) parts.sourceId groups

/-- Final acceptance predicate for selection, optimization and rebuilding. -/
def acceptsGroups (test : R → Asset I D → Bool) (groups : List (MountGroup (List S) S R))
    (tree : Hierarchy I S D) : Bool :=
  (tree.auditSourceGroups test groups).isEmpty

theorem acceptsGroups_iff :
    acceptsGroups test groups parts ↔ Assembly.issues parts = [] ∧
      ∀ g ∈ groups, Assembly.MeetsGroupBy parts (fun r a => test r a.content) parts.sourceId g := by
  rw [acceptsGroups,List.isEmpty_iff,auditSourceGroups,Assembly.auditGroupsBy_iff]

end Hierarchy

variable [DecidableEq I] (plan : AssetPlan I (List S) D)

/-- Select assets for all paths including the root. Each direct parent must be
listed, but children may appear before their parents. -/
def assembleTree (paths : List (List S)) : TreeResult I S D :=
  match missingPath? paths with
  | some p => .missingPath p
  | none =>
    match plan.select paths with
    | .duplicateIds => .duplicateIds
    | .duplicateSlots => .duplicatePaths
    | .conflict core => .conflict core
    | .selected bs => .built (Hierarchy.ofBindings paths bs)

def TreeSpec (paths : List (List S)) : TreeResult I S D → Prop
  | .missingPath p => p ∉ paths ∧ (p = [] ∨ ∃ q ∈ paths, q.dropLast = p)
  | .duplicateIds => ClosedPaths paths ∧ ¬ (plan.catalog.map Asset.id).Nodup
  | .duplicatePaths => ClosedPaths paths ∧ (plan.catalog.map Asset.id).Nodup ∧ ¬ paths.Nodup
  | .conflict core => ClosedPaths paths ∧ plan.Spec paths (.conflict core)
  | .built parts =>
    ClosedPaths paths ∧ (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup ∧
    Assembly.issues parts = [] ∧ parts.map (·.asset.id) = paths ∧
    ∃ bs, plan.Fits paths bs ∧ ∀ b ∈ bs, parts.source b.1 = some b.2

theorem assembleTree_sound (paths : List (List S)) :
    plan.TreeSpec paths (plan.assembleTree paths) := by
  unfold assembleTree
  split
  · rename_i p hit
    exact missingPath?_spec hit
  · rename_i hit
    have closed := (missingPath?_eq_none paths).mp hit
    have ok := plan.select_sound paths
    cases h : plan.select paths <;> rw [h] at ok
    · exact ⟨closed,ok⟩
    · exact ⟨closed,ok⟩
    · rename_i bs
      obtain ⟨ids,unique,fit⟩ := ok
      refine ⟨closed,ids,unique,Hierarchy.issues_ofBindings closed unique fit.1,?_,bs,fit,?_⟩
      · rw [Hierarchy.ids_ofBindings,fit.1]
      · intro b m
        exact Hierarchy.source_of_binding closed unique fit.1 m
    · exact ⟨closed,ok⟩

theorem assembleTree_iff (paths : List (List S)) :
    (∃ parts, plan.assembleTree paths = .built parts) ↔
      ClosedPaths paths ∧ (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup ∧ plan.Feasible paths := by
  have ok := plan.assembleTree_sound paths
  cases h : plan.assembleTree paths <;> rw [h] at ok
  · rename_i p
    refine iff_of_false (by simp) ?_
    rintro ⟨closed,_⟩
    apply ok.1
    rcases ok.2 with rfl | ⟨q,m,rfl⟩
    · exact closed.1
    · cases q with
      | nil => exact closed.1
      | cons x xs =>
        rw [List.dropLast_eq_take]
        exact closed.2 _ m _ (by simp)
  · exact iff_of_false (by simp) (fun x => ok.2 x.2.1)
  · exact iff_of_false (by simp) (fun x => ok.2.2 x.2.2.1)
  · exact iff_of_false (by simp) (fun x => ok.2.2.2.1 x.2.2.2)
  · obtain ⟨closed,ids,unique,_,_,bs,fit,_⟩ := ok
    exact iff_of_true (by simp) ⟨closed,ids,unique,bs,fit⟩

/-- Generate only layouts whose slots can be filled simultaneously.
Counts, resource limits and final checks remain the optimizer's responsibility. -/
def feasibleLayouts (required optional : List (List S)) :=
  pathLayoutsWhere required optional plan.canAssign plan.canAssign_sublist

theorem feasibleLayouts_eq (required optional : List (List S)) :
    plan.feasibleLayouts required optional =
      (pathLayouts required optional).filter plan.canAssign :=
  pathLayoutsWhere_eq _ _ _ plan.canAssign_sublist

theorem mem_feasibleLayouts {required optional ps : List (List S)} :
    ps ∈ plan.feasibleLayouts required optional ↔
      ps ∈ pathLayouts required optional ∧ ∃ parts, plan.assembleTree ps = .built parts := by
  rw [feasibleLayouts_eq,List.mem_filter,canAssign_iff,assembleTree_iff]
  exact ⟨fun ⟨mem,ok⟩ => ⟨mem,(pathLayouts_valid mem).1,ok⟩,
    fun ⟨mem,_,ok⟩ => ⟨mem,ok⟩⟩

variable [DecidableEq D]

/-- Every successful automatic assembly passes the same checks as an
independently supplied hierarchy. -/
theorem assembleTree_audit {paths : List (List S)} {parts : Hierarchy I S D}
    (hit : plan.assembleTree paths = .built parts) : plan.auditTree paths parts = [] := by
  have ok := plan.assembleTree_sound paths
  rw [hit] at ok
  obtain ⟨closed,ids,distinct,valid,keys,bindings⟩ := ok
  apply (plan.auditTree_iff ..).mpr
  refine ⟨valid,ids,distinct,closed,?_,?_,bindings⟩
  · intro p m
    rw [← keys]
    exact List.mem_map_of_mem m
  · unfold assembleTree at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    cases hit
    exact Hierarchy.links_ofBindings _ _

omit [DecidableEq I] [DecidableEq D] in
theorem Hierarchy.fitsMount_of_meets {R : Type} {paths : List (List S)}
    {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {test : R → Asset (List S) (Asset I D) → Bool} {spec : MountSpec (List S) S R}
    (ok : Assembly.Meets (Hierarchy.ofBindings paths bs) test spec) :
    Hierarchy.fitsMount paths (spec.root ++ spec.path) spec.allowedSlots := by
  obtain ⟨part,found,_,allowed⟩ := ok
  exact Hierarchy.fitsMount_of_lookup keys found allowed

end Gamelib.AssetPlan
