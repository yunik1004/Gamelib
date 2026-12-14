import Gamelib.Presentation.Selection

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

private def requiredPaths (paths : List (List S)) :=
  [] :: paths.map List.dropLast

def ClosedPaths (paths : List (List S)) : Prop :=
  [] ∈ paths ∧ ∀ p ∈ paths, ∀ i < p.length, p.take i ∈ paths

omit [DecidableEq S] in
private theorem all_prefixes {paths : List (List S)}
    (parents : ∀ q ∈ paths, q.dropLast ∈ paths)
    (p : List S) (mem : p ∈ paths) (i : Nat) (lt : i < p.length) : p.take i ∈ paths := by
  have parent := parents p mem
  by_cases eq : i = p.length - 1
  · simpa [List.dropLast_eq_take,eq] using parent
  · have less : i < p.dropLast.length := by simp; omega
    have h := all_prefixes parents p.dropLast parent i less
    rw [List.dropLast_eq_take,List.take_take,Nat.min_eq_left (by omega)] at h
    exact h
termination_by p.length
decreasing_by simp; omega

private theorem closed_iff (paths : List (List S)) :
    (requiredPaths paths).find? (fun p => !paths.contains p) = none ↔ ClosedPaths paths := by
  rw [List.find?_eq_none]
  simp only [requiredPaths,List.forall_mem_cons,List.forall_mem_map]
  simp
  constructor
  · exact fun h => ⟨h.1,all_prefixes h.2⟩
  · intro closed
    refine ⟨closed.1,?_⟩
    rintro (_ | ⟨x,xs⟩) m
    · exact closed.1
    · rw [List.dropLast_eq_take]
      exact closed.2 _ m _ (by simp)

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

variable [DecidableEq I] (plan : AssetPlan I (List S) D)

/-- Select assets for all paths including the root. Each direct parent must be
listed, but children may appear before their parents. -/
def assembleTree (paths : List (List S)) : TreeResult I S D :=
  match (requiredPaths paths).find? (fun p => !paths.contains p) with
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
    have absent := List.find?_some hit
    have mem := List.mem_of_find?_eq_some hit
    simp [requiredPaths] at mem
    exact ⟨by simpa using absent,mem⟩
  · rename_i hit
    have closed := (closed_iff paths).mp hit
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
      match (requiredPaths paths).find? (fun p => !paths.contains p) with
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
    cases h : (requiredPaths paths).find? (fun p => !paths.contains p) with
    | some p =>
      have bad : ¬ ClosedPaths paths := by rw [← closed_iff,h]; simp
      simp [bad]
    | none =>
      have closed := (closed_iff paths).mp h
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

variable (old : Hierarchy I S D) (cost : List S → Nat)

/-- Compare full source entries at requested paths. A new path counts as a
change. Paths outside the target design incur no cost. -/
def Hierarchy.changes (paths : List (List S)) (next : Hierarchy I S D) :=
  paths.filter fun p => old.source p != next.source p

private def retain (p : List S) (a : Asset I D) := old.source p == some a

private theorem missed_tree (next : Hierarchy I S D) {paths : List (List S)}
    {bs : List (List S × Asset I D)} (fit : plan.Fits paths bs)
    (all : ∀ b ∈ bs, next.source b.1 = some b.2) :
    missed (retain old) bs = old.changes paths next := by
  unfold missed Hierarchy.changes
  rw [← fit.1,List.filter_map]
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  intro b m
  simp [retain,all b m,bne]

/-- Rebuild the target paths with the least cost of replacing existing assets.
The previous assembly must pass structural checks, but may violate the new plan. -/
def rebuild (paths : List (List S)) :
    Option (Hierarchy I S D × List (List S) × Nat) :=
  if Assembly.issues old = [] ∧
      (requiredPaths paths).find? (fun p => !paths.contains p) = none then
    (plan.prefer (retain old) cost paths).map fun (bs,changed,total) =>
      (bs.map (node paths),changed,total)
  else none

theorem rebuild_valid {paths : List (List S)} {next : Hierarchy I S D}
    {changed : List (List S)} {total : Nat}
    (hit : plan.rebuild old cost paths = some (next,changed,total)) :
    Assembly.issues old = [] ∧ plan.auditTree paths next = [] ∧
    changed = old.changes paths next ∧ total = (changed.map cost).sum ∧
    ∀ other, plan.auditTree paths other = [] →
      total ≤ ((old.changes paths other).map cost).sum := by
  unfold rebuild at hit
  split at hit
  case isFalse => contradiction
  rename_i checks
  obtain ⟨valid,indices⟩ := checks
  have closed := (closed_iff paths).mp indices
  have spec := plan.prefer_spec (retain old) cost paths
  cases h : plan.prefer (retain old) cost paths with
  | none => simp [h] at hit
  | some result =>
    obtain ⟨bs,ms,n⟩ := result
    rw [h] at spec
    obtain ⟨ids,unique,fit,miss,score,best⟩ := spec
    simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    have all (b) (m : b ∈ bs) :
        Hierarchy.source (bs.map (node paths)) b.1 = some b.2 := by
      rw [Hierarchy.source,resolve_node closed unique fit.1 m]
      rfl
    refine ⟨valid,?_,miss.trans (plan.missed_tree _ _ fit all),score,?_⟩
    · apply (plan.auditTree_iff ..).mpr
      refine ⟨nodes_valid closed unique fit.1,ids,unique,closed,?_,?_,bs,fit,all⟩
      · rw [List.forall_mem_map]
        intro b m
        change b.1 ∈ paths
        rw [← fit.1]
        exact List.mem_map_of_mem m
      · rw [List.forall_mem_map]
        intro b _ m hm
        exact ((mem_children paths b.1 m).mp hm).2
    · intro other ok
      obtain ⟨_,_,_,_,_,_,ys,good,resolved⟩ := (plan.auditTree_iff ..).mp ok
      rw [← plan.missed_tree old other good resolved]
      exact best ys good

theorem rebuild_iff (paths : List (List S)) :
    (plan.rebuild old cost paths).isSome ↔
      Assembly.issues old = [] ∧ ∃ next, plan.auditTree paths next = [] := by
  constructor
  · intro yes
    obtain ⟨⟨next,ms,n⟩,hit⟩ := Option.isSome_iff_exists.mp yes
    have ok := plan.rebuild_valid old cost hit
    exact ⟨ok.1,next,ok.2.1⟩
  · rintro ⟨valid,next,ok⟩
    obtain ⟨_,ids,unique,closed,_,_,bs,fit,_⟩ := (plan.auditTree_iff ..).mp ok
    have spec := plan.prefer_spec (retain old) cost paths
    cases h : plan.prefer (retain old) cost paths with
    | none =>
      rw [h] at spec
      exact (spec ⟨ids,unique,bs,fit⟩).elim
    | some result =>
      obtain ⟨ys,ms,n⟩ := result
      rw [rebuild,ite_eq_left ⟨valid,(closed_iff paths).mpr closed⟩,h]
      rfl

end Gamelib.AssetPlan
