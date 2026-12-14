import Gamelib.Presentation.Hierarchy.Paths
import Gamelib.Presentation.Selection.Basic

namespace Gamelib.AssetPlan

/-- Each path identifies one instance. Its payload retains the source asset. -/
abbrev Hierarchy (I S D : Type) := Assembly (List S) S (Asset I D)

inductive TreeResult (I S D : Type) where
  | missingPath (path : List S)
  | duplicateIds
  | duplicatePaths
  | conflict (paths : List (List S))
  | built (parts : Hierarchy I S D)
  deriving Repr

variable {I S D : Type} [DecidableEq S]

omit [DecidableEq S] in
private theorem depth_bound {paths : List (List S)} (h : ClosedPaths paths)
    {p : List S} (mem : p ∈ paths) : p.length < paths.length := by
  have sub : List.range (p.length+1) ⊆ paths.map List.length := by
    intro i m
    have le := Nat.le_of_lt_succ (List.mem_range.mp m)
    refine List.mem_map.mpr ⟨p.take i,?_,List.length_take_of_le le⟩
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · simpa using mem
    · exact h.2 p mem i lt
  have len := List.nodup_range.length_le_of_subset sub
  simp only [List.length_range,List.length_map] at len
  omega

private def link (p q : List S) : Option (Mount S (List S)) := do
  let s ← q[p.length]?
  if p ++ [s] = q then some ⟨s,q⟩ else none

private def children (paths : List (List S)) (p : List S) := paths.filterMap (link p)

private theorem link_iff (p q : List S) (m : Mount S (List S)) :
    link p q = some m ↔ q = p ++ [m.slot] ∧ m.child = q := by
  constructor
  · unfold link
    cases q[p.length]? with
    | none => simp
    | some s =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      · rintro h
        cases h
        simp_all
      · simp
  · obtain ⟨s,c⟩ := m
    dsimp only
    rintro ⟨rfl,rfl⟩
    simp [link]

private theorem mem_children (paths : List (List S)) (p : List S) (m : Mount S (List S)) :
    m ∈ children paths p ↔ m.child ∈ paths ∧ m.child = p ++ [m.slot] := by
  simp only [children,List.mem_filterMap,link_iff]
  grind

private theorem children_unique {paths : List (List S)} (h : paths.Nodup) (p : List S) :
    ((children paths p).map Mount.slot).Nodup := by
  induction paths with
  | nil => simp [children]
  | cons q qs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp h
    unfold children
    rw [List.filterMap_cons]
    cases hit : link p q with
    | none => exact ih unique
    | some m =>
      refine List.nodup_cons.mpr ⟨?_,ih unique⟩
      rintro mem
      obtain ⟨n,hn,eq⟩ := List.mem_map.mp mem
      obtain ⟨inside,same⟩ := (mem_children qs p n).mp hn
      rw [same,eq,← ((link_iff ..).mp hit).1] at inside
      exact fresh inside

private def node (paths : List (List S)) (b : List S × Asset I D) :
    Part (List S) S (Asset I D) :=
  ⟨⟨b.1,b.2.intent,b.2⟩,children paths b.1⟩

private theorem nodes_valid {paths : List (List S)} (closed : ClosedPaths paths)
    (unique : paths.Nodup) {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths) :
    Assembly.issues (bs.map (node paths)) = [] := by
  have ids : (bs.map (node paths)).map (·.asset.id) = paths := by
    simpa [node,Function.comp_def] using keys
  apply Assembly.issues_eq_nil_of_rank _ (fun p => paths.length - p.length)
  · rw [ids]; exact unique
  · simp only [List.forall_mem_map]
    exact fun b _ => children_unique unique b.1
  · rw [ids]
    simp only [List.forall_mem_map]
    exact fun b _ m hm => ((mem_children paths b.1 m).mp hm).1
  · intro p _
    have len := congrArg List.length ids
    simp only [List.length_map] at len ⊢
    omega
  · simp only [List.forall_mem_map]
    intro b _ m hm
    obtain ⟨mem,eq⟩ := (mem_children paths b.1 m).mp hm
    have lt := depth_bound closed mem
    change paths.length - m.child.length < paths.length - b.1.length
    rw [eq,List.length_append,List.length_singleton] at lt ⊢
    omega

private theorem find_node {paths : List (List S)} (unique : paths.Nodup)
    {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {b : List S × Asset I D} (mem : b ∈ bs) :
    Assembly.findPart (bs.map (node paths)) b.1 = some (node paths b) := by
  have ids : ((bs.map (node paths)).map (·.asset.id)).Nodup := by
    simpa [node,Function.comp_def,keys] using unique
  exact find_unique (fun x : Part (List S) S (Asset I D) => x.asset.id)
    ids (List.mem_map_of_mem mem)

private theorem step {paths : List (List S)} (unique : paths.Nodup)
    {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {p : List S} {s : S} (parent : p ∈ paths) (child : p ++ [s] ∈ paths) :
    Assembly.child (bs.map (node paths)) p s = some (p ++ [s]) := by
  rw [← keys] at parent
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp parent
  have mounted : (⟨s,b.1 ++ [s]⟩ : Mount S (List S)) ∈ children paths b.1 :=
    (mem_children ..).mpr ⟨child,rfl⟩
  have hit := find_unique Mount.slot (children_unique unique b.1) mounted
  unfold Assembly.child
  rw [find_node unique keys mem]
  simp [node,hit]

private theorem resolve_node {paths : List (List S)} (closed : ClosedPaths paths)
    (unique : paths.Nodup) {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {b : List S × Asset I D} (mem : b ∈ bs) :
    Assembly.resolve (bs.map (node paths)) [] b.1 = some (node paths b).asset := by
  have inside (i : Nat) (le : i ≤ b.1.length) : b.1.take i ∈ paths := by
    have h : b.1 ∈ paths := by rw [← keys]; exact List.mem_map_of_mem mem
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · simpa using h
    · exact closed.2 b.1 h i lt
  have walk (i : Nat) (le : i ≤ b.1.length) :
      (b.1.take i).foldlM (Assembly.child (bs.map (node paths))) [] = some (b.1.take i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have lt : i < b.1.length := le
      have next := inside (i+1) le
      rw [List.take_succ_eq_append_getElem lt] at next ⊢
      rw [List.foldlM_append,ih (Nat.le_of_lt lt)]
      simp [step unique keys (inside i (Nat.le_of_lt lt)) next]
  have reached := walk b.1.length (Nat.le_refl _)
  rw [List.take_length] at reached
  simp [Assembly.resolve,reached,find_node unique keys mem]

/-- Look up the original catalog entry at an instance path. -/
def Hierarchy.source (parts : Hierarchy I S D) (path : List S) : Option (Asset I D) :=
  (Assembly.resolve parts [] path).map Asset.content

namespace Hierarchy
variable {R : Type} (parts : Hierarchy I S D)

/-- Read the catalog ID of an instance, even when a group uses a non-root anchor. -/
def sourceId (instanceId : List S) : Option I :=
  (Assembly.findPart parts instanceId).map fun p => p.asset.content.id

theorem sourceId_of_resolve {root path : List S} {a : Asset (List S) (Asset I D)}
    (hit : Assembly.resolve parts root path = some a) :
    parts.sourceId a.id = some a.content.id := by
  have eq := Assembly.resolve_append parts hit []
  rw [List.append_nil,hit] at eq
  unfold sourceId
  unfold Assembly.resolve at eq
  cases h : Assembly.findPart parts a.id with
  | none => simp [h] at eq
  | some p =>
    simp [h] at eq
    simp [eq]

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
    | .selected bs => .built (bs.map (node paths))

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
      refine ⟨closed,ids,unique,nodes_valid closed unique fit.1,?_,bs,fit,?_⟩
      · simpa [node,Function.comp_def] using fit.1
      · intro b m
        rw [Hierarchy.source,resolve_node closed unique fit.1 m]
        rfl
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

private def readTree (parts : Hierarchy I S D) (paths : List (List S)) :=
  paths.filterMap fun p => (parts.source p).map (p,·)

omit [DecidableEq I] in
private theorem readTree_mem (parts : Hierarchy I S D) (paths : List (List S))
    (b : List S × Asset I D) :
    b ∈ readTree parts paths ↔ b.1 ∈ paths ∧ parts.source b.1 = some b.2 := by
  simp only [readTree,List.mem_filterMap,Option.map_eq_some_iff]
  grind

omit [DecidableEq I] in
private theorem readTree_keys (parts : Hierarchy I S D) (paths : List (List S))
    (all : ∀ p ∈ paths, (parts.source p).isSome) :
    (readTree parts paths).map Prod.fst = paths := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at all
    obtain ⟨a,hit⟩ := Option.isSome_iff_exists.mp all.1
    simp [readTree,hit] at ih ⊢
    exact ih all.2

omit [DecidableEq I] in
private theorem readTree_eq (parts : Hierarchy I S D) (bs : List (List S × Asset I D))
    (all : ∀ b ∈ bs, parts.source b.1 = some b.2) :
    readTree parts (bs.map Prod.fst) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.forall_mem_cons] at all
    simp [readTree,all.1]
    simpa [readTree] using ih all.2

private def pairIssues : List (List S × Asset I D) → List (TreeIssue I S)
  | [] => []
  | b :: bs =>
    bs.flatMap (fun c =>
      (if plan.relates b.1 c.1 b.2 c.2 then [] else [.incompatible b.1 c.1]) ++
      (if plan.relates c.1 b.1 c.2 b.2 then [] else [.incompatible c.1 b.1])) ++
      pairIssues bs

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
  let bs := readTree parts paths
  (paths.filter fun p => (parts.source p).isNone).map TreeIssue.missing ++
    bs.flatMap plan.sourceIssues ++ plan.pairIssues bs

private theorem checkSources_iff (paths : List (List S)) (parts : Hierarchy I S D) :
    plan.checkSources paths parts = [] ↔
      ∃ bs, plan.Fits paths bs ∧ ∀ b ∈ bs, parts.source b.1 = some b.2 := by
  simp only [checkSources,List.append_eq_nil_iff,List.map_eq_nil_iff,List.filter_eq_nil_iff,
    List.flatMap_eq_nil_iff,sourceIssues_iff,pairIssues_iff]
  constructor
  · rintro ⟨⟨all,eligible⟩,related⟩
    refine ⟨readTree parts paths,⟨readTree_keys parts paths ?_,eligible,related⟩,
      fun b m => ((readTree_mem parts paths b).mp m).2⟩
    intro p mem
    have ok := all p mem
    cases h : parts.source p <;> simp_all
  · rintro ⟨bs,⟨rfl,eligible,related⟩,all⟩
    rw [readTree_eq parts bs all]
    refine ⟨⟨?_,eligible⟩,related⟩
    rw [List.forall_mem_map]
    intro b m
    simp [all b m]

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
    rw [List.forall_mem_map]
    intro b _ m hm
    exact ((mem_children paths b.1 m).mp hm).2

/-- Build instances from path bindings without checking the catalog or the paths. -/
def Hierarchy.ofBindings (paths : List (List S)) (bs : List (List S × Asset I D)) :
    Hierarchy I S D :=
  bs.map (node paths)

omit [DecidableEq I] [DecidableEq D] in
private theorem lookup_binding {paths : List (List S)} {bs : List (List S × Asset I D)}
    {p : List S} {part : Part (List S) S (Asset I D)}
    (hit : Assembly.findPart (Hierarchy.ofBindings paths bs) p = some part) :
    ∃ b ∈ bs, b.1 = p ∧ node paths b = part := by
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  have same := List.find?_some hit
  exact ⟨b,m,eq_of_beq same,rfl⟩

omit [DecidableEq I] [DecidableEq D] in
private theorem walk_binding {paths : List (List S)} {bs : List (List S × Asset I D)}
    {root tail target : List S}
    (walk : tail.foldlM (Assembly.child (Hierarchy.ofBindings paths bs)) root = some target) :
    root ++ tail = target := by
  induction tail generalizing root with
  | nil => simpa using walk
  | cons s rest ih =>
    simp only [List.foldlM_cons,Option.bind_eq_bind,Assembly.child,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at walk
    obtain ⟨next,⟨part,found,m,hit,rfl⟩,more⟩ := walk
    obtain ⟨b,_,rfl,rfl⟩ := lookup_binding found
    have child := ((mem_children paths b.1 m).mp (List.mem_of_find?_eq_some hit)).2
    have same := List.find?_some hit
    have slot : m.slot = s := eq_of_beq same
    rw [← ih more,child,slot,List.append_assoc]
    rfl

omit [DecidableEq I] [DecidableEq D] in
theorem Hierarchy.binding_of_resolve {paths : List (List S)} {bs : List (List S × Asset I D)}
    {root tail : List S} {a : Asset (List S) (Asset I D)}
    (hit : Assembly.resolve (Hierarchy.ofBindings paths bs) root tail = some a) :
    ∃ b ∈ bs, root ++ tail = b.1 ∧ a = ⟨b.1,b.2.intent,b.2⟩ := by
  simp only [Assembly.resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at hit
  obtain ⟨target,walk,part,found,rfl⟩ := hit
  obtain ⟨b,m,rfl,rfl⟩ := lookup_binding found
  exact ⟨b,m,walk_binding walk,rfl⟩

/-- Check that a path exists and all its direct child slots are permitted. -/
def Hierarchy.fitsMount (paths : List (List S)) (p : List S) (allowed : Option (List S)) :=
  paths.contains p && match allowed with
    | none => true
    | some slots => (children paths p).all fun m => slots.contains m.slot

omit [DecidableEq I] [DecidableEq D] in
theorem Hierarchy.fitsMount_of_meets {R : Type} {paths : List (List S)}
    {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {test : R → Asset (List S) (Asset I D) → Bool} {spec : MountSpec (List S) S R}
    (ok : Assembly.Meets (Hierarchy.ofBindings paths bs) test spec) :
    Hierarchy.fitsMount paths (spec.root ++ spec.path) spec.allowedSlots := by
  obtain ⟨part,found,_,allowed⟩ := ok
  obtain ⟨target,walk,hit⟩ := Option.bind_eq_some_iff.mp found
  rw [walk_binding walk]
  obtain ⟨b,m,rfl,rfl⟩ := lookup_binding hit
  have mem : b.1 ∈ paths := by rw [← keys]; exact List.mem_map_of_mem m
  unfold Hierarchy.fitsMount
  simp only [List.contains_iff_mem,mem,Bool.and_eq_true,true_and]
  cases h : spec.allowedSlots with
  | none => rfl
  | some slots => exact List.all_eq_true.mpr fun c mc =>
      List.contains_iff_mem.mpr (allowed slots h c mc)

omit [DecidableEq I] [DecidableEq D] in
/-- In a closed layout, a binding resolves from any ancestor on its path. -/
theorem Hierarchy.resolve_binding {paths : List (List S)} (closed : ClosedPaths paths)
    (unique : paths.Nodup) {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {b : List S × Asset I D} (mem : b ∈ bs) {root tail : List S} (eq : root ++ tail = b.1) :
    Assembly.resolve (Hierarchy.ofBindings paths bs) root tail =
      some ⟨b.1,b.2.intent,b.2⟩ := by
  have target : b.1 ∈ paths := by rw [← keys]; exact List.mem_map_of_mem mem
  have parent : root ∈ paths := by
    rw [← eq] at target
    cases tail with
    | nil => simpa using target
    | cons s rest =>
      have h := closed.2 _ target root.length (by simp)
      simpa using h
  rw [← keys] at parent
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp parent
  have found : Assembly.resolve (Hierarchy.ofBindings paths bs) [] a.1 =
      some (node paths a).asset := resolve_node closed unique keys ha
  have full := Assembly.resolve_append _ found tail
  rw [eq] at full
  exact full.symm.trans (resolve_node closed unique keys mem)

omit [DecidableEq I] [DecidableEq D] in
theorem bindings_conform {paths : List (List S)} {bs : List (List S × Asset I D)}
    (closed : ClosedPaths paths) (ids : (plan.catalog.map Asset.id).Nodup)
    (unique : paths.Nodup) (fit : plan.Fits paths bs) :
    plan.Conforms paths (Hierarchy.ofBindings paths bs) ∧
      ∀ b ∈ bs, (Hierarchy.ofBindings paths bs).source b.1 = some b.2 := by
  have all (b) (m : b ∈ bs) :
      (Hierarchy.ofBindings paths bs).source b.1 = some b.2 := by
    rw [Hierarchy.ofBindings,Hierarchy.source,resolve_node closed unique fit.1 m]
    rfl
  refine ⟨⟨nodes_valid closed unique fit.1,ids,unique,closed,?_,?_,bs,fit,all⟩,all⟩
  · rw [Hierarchy.ofBindings,List.forall_mem_map]
    intro b m
    change b.1 ∈ paths
    rw [← fit.1]
    exact List.mem_map_of_mem m
  · rw [Hierarchy.ofBindings,List.forall_mem_map]
    intro b _ m hm
    exact ((mem_children paths b.1 m).mp hm).2

end Gamelib.AssetPlan
