import Gamelib.Presentation.Hierarchy.Bindings
import Gamelib.Presentation.Selection.Model

/-! Compare an existing hierarchy with its catalog, paths and directed slot rules. -/

namespace Gamelib.AssetPlan

variable {I S D : Type} [DecidableEq S]

variable [DecidableEq I] (plan : AssetPlan I (List S) D)

inductive TreeIssue (I S : Type) where
  | invalid (problem : AssetIssue (List S) S)
  | duplicateIds
  | duplicatePaths
  | missingParent (path : List S)
  | extra (path : List S)
  | wrongLink (parent : List S) (slot : S) (target : List S)
  | missing (path : List S)
  | unknown (path : List S) (id : I)
  | changed (path : List S) (id : I)
  | ineligible (path : List S) (id : I)
  | incompatible (fromPath toPath : List S)
  deriving Repr, DecidableEq

private def linksAt (p : Part (List S) S (Asset I D)) : List (TreeIssue I S) :=
  (p.children.filter fun m => m.child != p.asset.id ++ [m.slot]).map fun m =>
    .wrongLink p.asset.id m.slot m.child

private def pairIssues : List (List S × Asset I D) → List (TreeIssue I S)
  | [] => []
  | b :: bs =>
    bs.flatMap (fun c =>
      (if plan.relates b.1 c.1 b.2 c.2 then [] else [.incompatible b.1 c.1]) ++
      (if plan.relates c.1 b.1 c.2 b.2 then [] else [.incompatible c.1 b.1])) ++
      pairIssues bs

private def collectPairs : List (List S × Asset I D) → List (TreeIssue I S) → List (TreeIssue I S)
  | [], acc => acc.reverse
  | b :: bs, acc =>
    collectPairs bs (bs.foldl (fun out c =>
      let out := if plan.relates b.1 c.1 b.2 c.2 then out else .incompatible b.1 c.1 :: out
      if plan.relates c.1 b.1 c.2 b.2 then out else .incompatible c.1 b.1 :: out) acc)

omit [DecidableEq S] [DecidableEq I] in
private theorem collectPairs_eq (bs : List (List S × Asset I D)) (acc : List (TreeIssue I S)) :
    plan.collectPairs bs acc = acc.reverse ++ plan.pairIssues bs := by
  induction bs generalizing acc with
  | nil => simp [collectPairs,pairIssues]
  | cons b bs ih =>
    rw [collectPairs,ih,pairIssues,← List.append_assoc]
    congr 1
    clear ih
    induction bs generalizing acc with
    | nil => simp
    | cons c cs ih =>
      rw [List.foldl_cons,ih,List.flatMap_cons]
      split <;> split <;> simp_all

omit [DecidableEq S] [DecidableEq I] in
private theorem pairIssues_iff (bs : List (List S × Asset I D)) :
    plan.pairIssues bs = [] ↔ bs.Pairwise (fun a b =>
      plan.relates a.1 b.1 a.2 b.2 ∧ plan.relates b.1 a.1 b.2 a.2) := by
  induction bs with
  | nil => simp [pairIssues]
  | cons b bs ih =>
    simp [pairIssues,List.flatMap_eq_nil_iff,ih,List.pairwise_cons]

variable [DecidableEq D]

private def sourceIssues (b : List S × Asset I D) : List (TreeIssue I S) :=
  if b.2 ∈ plan.catalog then
    if plan.eligible b.1 b.2 then [] else [.ineligible b.1 b.2.id]
  else if plan.catalog.any (fun a => a.id == b.2.id) then [.changed b.1 b.2.id]
  else [.unknown b.1 b.2.id]

omit [DecidableEq S] in
private theorem sourceIssues_iff (b : List S × Asset I D) :
    plan.sourceIssues b = [] ↔ b.2 ∈ plan.catalog ∧ plan.eligible b.1 b.2 := by
  unfold sourceIssues
  split <;> split <;> simp_all

private def checkSources (paths : List (List S)) (parts : Hierarchy I S D) :=
  let (missing,bs) := parts.resolveSources paths
  missing.map TreeIssue.missing ++ bs.flatMap plan.sourceIssues ++ plan.collectPairs bs []

private theorem checkSources_eq (paths : List (List S)) (parts : Hierarchy I S D) :
    let found := paths.filterMap fun p => (parts.source p).map (p,·)
    plan.checkSources paths parts =
      (paths.filter fun p => (parts.source p).isNone).map TreeIssue.missing ++
      found.flatMap plan.sourceIssues ++ plan.pairIssues found := by
  simp [checkSources,Hierarchy.resolveSources_eq,collectPairs_eq]

private theorem checkSources_iff (paths : List (List S)) (parts : Hierarchy I S D) :
    plan.checkSources paths parts = [] ↔
      ∃ bs, plan.Fits paths bs ∧ ∀ b ∈ bs, parts.source b.1 = some b.2 := by
  unfold checkSources
  generalize h : parts.resolveSources paths = result
  obtain ⟨missing,found⟩ := result
  simp only [collectPairs_eq,List.reverse_nil,List.nil_append,
    List.append_eq_nil_iff,List.map_eq_nil_iff,List.flatMap_eq_nil_iff,sourceIssues_iff,
    pairIssues_iff]
  constructor
  · rintro ⟨⟨rfl,eligible⟩,related⟩
    obtain ⟨keys,all⟩ := (parts.resolveSources_eq_iff paths found).mp h
    exact ⟨found,⟨keys,eligible,related⟩,all⟩
  · rintro ⟨bs,⟨keys,eligible,related⟩,all⟩
    rw [(parts.resolveSources_eq_iff paths bs).mpr ⟨keys,all⟩] at h
    cases h
    exact ⟨⟨rfl,eligible⟩,related⟩

/-- Check an independently supplied hierarchy against the catalog and all
slot rules. Instance order is irrelevant. Reject ambiguous structure first. -/
def auditTree (paths : List (List S)) (parts : Hierarchy I S D) : List (TreeIssue I S) :=
  match Assembly.issues parts with
  | problem :: rest => (problem :: rest).map .invalid
  | [] =>
    if ¬ (plan.catalog.map Asset.id).Nodup then [.duplicateIds]
    else if ¬ paths.Nodup then [.duplicatePaths]
    else
      match missingPath? paths with
      | some p => [.missingParent p]
      | none =>
        ((parts.map (·.asset.id)).filter fun p => !paths.contains p).map .extra ++
          parts.flatMap linksAt ++ plan.checkSources paths parts

def Conforms (paths : List (List S)) (parts : Hierarchy I S D) :=
  Assembly.issues parts = [] ∧ (plan.catalog.map Asset.id).Nodup ∧ paths.Nodup ∧
  ClosedPaths paths ∧ (∀ p ∈ parts, p.asset.id ∈ paths) ∧
  (∀ p ∈ parts, ∀ m ∈ p.children, m.child = p.asset.id ++ [m.slot]) ∧
  ∃ bs, plan.Fits paths bs ∧ ∀ b ∈ bs, parts.source b.1 = some b.2

theorem auditTree_iff (paths : List (List S)) (parts : Hierarchy I S D) :
    plan.auditTree paths parts = [] ↔ plan.Conforms paths parts := by
  unfold auditTree Conforms
  cases Assembly.issues parts with
  | cons => simp
  | nil =>
    by_cases unique : (plan.catalog.map Asset.id).Nodup
    case neg => simp [unique]
    by_cases distinct : paths.Nodup
    case neg => simp [unique,distinct]
    simp only [unique,distinct,not_true_eq_false,ite_false,true_and]
    cases h : missingPath? paths with
    | some p =>
      have bad : ¬ ClosedPaths paths := by rw [← missingPath?_eq_none,h]; simp
      simp [bad]
    | none =>
      have closed := (missingPath?_eq_none paths).mp h
      simp only [closed,true_and,List.append_eq_nil_iff,checkSources_iff,
        List.flatMap_eq_nil_iff,linksAt,List.map_eq_nil_iff,List.filter_eq_nil_iff,
        List.forall_mem_map]
      simp [and_assoc]

omit [DecidableEq I] [DecidableEq D] in
theorem bindings_conform {paths : List (List S)} {bs : List (List S × Asset I D)}
    (closed : ClosedPaths paths) (ids : (plan.catalog.map Asset.id).Nodup)
    (unique : paths.Nodup) (fit : plan.Fits paths bs) :
    plan.Conforms paths (Hierarchy.ofBindings paths bs) ∧
      ∀ b ∈ bs, (Hierarchy.ofBindings paths bs).source b.1 = some b.2 := by
  have all := fun b m => Hierarchy.source_of_binding closed unique fit.1 (b := b) m
  refine ⟨⟨Hierarchy.issues_ofBindings closed unique fit.1,ids,unique,closed,?_,
    Hierarchy.links_ofBindings paths bs,bs,fit,all⟩,all⟩
  rw [Hierarchy.ofBindings,List.forall_mem_map]
  intro b m
  change b.1 ∈ paths
  rw [← fit.1]
  exact List.mem_map_of_mem m

end Gamelib.AssetPlan
