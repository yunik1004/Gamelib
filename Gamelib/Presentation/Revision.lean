import Gamelib.Presentation.Assembly

namespace Gamelib

/-- Replace the complete payload of the asset found at a mount path. -/
structure ContentEdit (I S D : Type) where
  target : MountPath I S
  value : D
  deriving Repr, DecidableEq

inductive RevisionIssue (I S R : Type) where
  | invalid (errors : List (AssetIssue I S))
  | unresolved (target : MountPath I S)
  | conflict (id : I) (first current : MountPath I S)
  | rejected (errors : List (MountIssue I S R))
  deriving Repr, DecidableEq

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (test : R → Asset I D → Bool)
  (edits : List (ContentEdit I S D)) (specs : List (MountSpec I S R))

private def targets :=
  edits.map fun e => ((parts.resolve e.target.root e.target.path).map Asset.id,e)

private def firstEdit (rows : List (Option I × ContentEdit I S D)) (id : I) :=
  (rows.find? fun row => row.1 == some id).map Prod.snd

private def replacement (lookup : I → Option (ContentEdit I S D)) (id : I) (old : D) :=
  ((lookup id).map ContentEdit.value).getD old

private def update (rows : List (Option I × ContentEdit I S D)) :=
  replacement (firstEdit rows)

variable [DecidableEq D]

private def checkEdit (lookup : I → Option (ContentEdit I S D))
    (row : Option I × ContentEdit I S D) : Option (RevisionIssue I S R) := do
  let some id := row.1 | return .unresolved row.2.target
  let some prior := lookup id | return .unresolved row.2.target
  if prior.value = row.2.value then none
  else return .conflict id prior.target row.2.target

private def problem (rows : List (Option I × ContentEdit I S D)) :=
  checkEdit (R := R) (firstEdit rows)

/-- Resolve edits against the original assembly. Shared IDs must receive the
same value. Audit the final combination, including any unedited paths in specs. -/
def reviseMany : Except (RevisionIssue I S R) (Assembly I S D) :=
  match parts.issues with
  | err :: rest => .error (.invalid (err :: rest))
  | [] =>
    let rows := parts.targets edits
    match rows.findSome? (problem rows) with
    | some issue => .error issue
    | none =>
      let updated := parts.mapContent (update rows)
      match updated.audit test specs with
      | [] => .ok updated
      | err :: rest => .error (.rejected (err :: rest))

private def indexedEdits [Hashable I] (rows : List (Option I × ContentEdit I S D)) :=
  let table := Internal.firstTable Prod.fst Prod.snd rows
  fun i : I => table[some i]?

omit [DecidableEq D] [DecidableEq S] in
private theorem indexedEdits_eq [Hashable I] (rows : List (Option I × ContentEdit I S D)) :
    indexedEdits rows = firstEdit rows := by
  funext i
  simp only [indexedEdits,Internal.firstTable_eq,firstEdit]
  congr 2
  funext row
  apply Bool.eq_iff_iff.mpr
  simp

/-- Preview a batch without rebuilding the catalog. Index the first edit to each
asset once for both conflict detection and subsequent payload lookups. -/
def AuditPlan.reviseMany [Hashable I] (plan : AuditPlan I S D)
    (accept : R → Asset I D → Bool) (changes : List (ContentEdit I S D))
    (checks : List (MountSpec I S R)) : Except (RevisionIssue I S R) (AuditPlan I S D) :=
  match plan.errors with
  | err :: rest => .error (.invalid (err :: rest))
  | [] =>
    let rows := changes.map fun e =>
      ((plan.index.resolve e.target.root e.target.path).map Asset.id,e)
    let lookup := indexedEdits rows
    match rows.findSome? (checkEdit lookup) with
    | some issue => .error issue
    | none =>
      let preview := plan.mapContent (replacement lookup)
      match preview.audit accept checks with
      | [] => .ok preview
      | err :: rest => .error (.rejected (err :: rest))

/-- Prepared and direct batches agree on the entire revised plan or the first error. -/
@[simp] theorem prepareAudit_reviseMany [Hashable I] [Hashable S] :
    parts.prepareAudit.reviseMany test edits specs =
      (parts.reviseMany test edits specs).map (fun a => a.prepareAudit) := by
  have errors := parts.prepareAudit_errors
  have idx : parts.prepareAudit.index = parts.index := rfl
  simp only [AuditPlan.reviseMany,errors,idx,index_resolve,indexedEdits_eq,
    prepareAudit_mapContent,prepareAudit_audit,reviseMany,problem,targets,update]
  split
  · rfl
  split
  · rfl
  split <;> rfl

/-- Exporting a checked preview gives exactly the direct batch result,
including part order and any failure diagnostic. -/
theorem materialize_reviseMany [Hashable I] [Hashable S] :
    (parts.prepareAudit.reviseMany test edits specs).map AuditPlan.materialize =
      parts.reviseMany test edits specs := by
  rw [prepareAudit_reviseMany]
  cases parts.reviseMany test edits specs <;> simp [Except.map]

/-- Each targeted ID gets a single replacement regardless of its old value.
Every other ID keeps its content. -/
def Applies (f : I → D → D) : Prop :=
  (∀ e ∈ edits, ∃ x, parts.resolve e.target.root e.target.path = some x ∧
    ∀ old, f x.id old = e.value) ∧
  ∀ id, (∀ e ∈ edits, (parts.resolve e.target.root e.target.path).map Asset.id ≠ some id) →
    ∀ old, f id old = old

private theorem consistent (ok : (parts.targets edits).findSome?
    (problem (R := R) (parts.targets edits)) = none) :
    parts.Applies edits (update (parts.targets edits)) := by
  constructor
  · intro e mem
    have h := List.findSome?_eq_none_iff.mp ok _ (List.mem_map_of_mem mem)
    cases hit : parts.resolve e.target.root e.target.path with
    | none => simp [problem,checkEdit,hit] at h
    | some x =>
      refine ⟨x,rfl,?_⟩
      cases found : firstEdit (parts.targets edits) x.id with
      | none => simp [problem,checkEdit,hit,found] at h
      | some prior =>
        simp [problem,checkEdit,hit,found] at h
        simp [update,replacement,found,h]
  · intro id unused old
    have missing : firstEdit (parts.targets edits) id = none := by
      unfold firstEdit
      rw [List.find?_eq_none.mpr]
      · rfl
      intro row mem
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
      simpa using unused e he
    simp [update,replacement,missing]

omit [DecidableEq D] in
private theorem applies_first {f : I → D → D} (ok : parts.Applies edits f)
    {id : I} {e : ContentEdit I S D} (mem : e ∈ edits)
    (target : (parts.resolve e.target.root e.target.path).map Asset.id = some id) :
    ∃ prior, firstEdit (parts.targets edits) id = some prior ∧ prior.value = e.value := by
  unfold firstEdit
  cases found : (parts.targets edits).find? (fun row => row.1 == some id) with
  | none =>
    exact (List.find?_eq_none.mp found _ (List.mem_map_of_mem mem) (by simp [target])).elim
  | some row =>
    have hit := List.find?_some found
    obtain ⟨prior,hp,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    obtain ⟨x,hx,fx⟩ := ok.1 e mem
    obtain ⟨y,hy,fy⟩ := ok.1 prior hp
    simp [hx] at target
    simp [hy] at hit
    refine ⟨prior,rfl,?_⟩
    exact (fy e.value).symm.trans (by rw [hit,← target]; exact fx e.value)

private theorem noProblem {f : I → D → D} (ok : parts.Applies edits f) :
    (parts.targets edits).findSome? (problem (R := R) (parts.targets edits)) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro row mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,hx,_⟩ := ok.1 e he
  obtain ⟨prior,first,same⟩ := parts.applies_first edits ok (id := x.id) he (by simp [hx])
  simp [problem,checkEdit,hx,first,same]

omit [DecidableEq D] in
theorem Applies.unique {f g : I → D → D} (a : parts.Applies edits f)
    (b : parts.Applies edits g) : f = g := by
  funext id old
  by_cases unused : ∀ e ∈ edits,
      (parts.resolve e.target.root e.target.path).map Asset.id ≠ some id
  · rw [a.2 id unused,b.2 id unused]
  · simp at unused
    obtain ⟨e,he,hit⟩ := unused
    obtain ⟨x,hx,fx⟩ := a.1 e he
    obtain ⟨y,hy,gy⟩ := b.1 e he
    rw [hx] at hy
    cases hy
    simp [hx] at hit
    rw [← hit,fx,gy]

theorem reviseMany_iff (updated : Assembly I S D) :
    parts.reviseMany test edits specs = .ok updated ↔
      parts.issues = [] ∧ (∀ s ∈ specs, updated.Meets test s) ∧
      ∃ f, parts.Applies edits f ∧ updated = parts.mapContent f := by
  constructor
  · unfold reviseMany
    intro ok
    split at ok
    case h_1 => contradiction
    rename_i valid
    dsimp only at ok
    split at ok
    case h_1 => contradiction
    rename_i clean
    split at ok
    case h_2 => contradiction
    rename_i audit
    cases ok
    exact ⟨valid,((audit_iff _ _ _).mp audit).2,_,parts.consistent edits clean,rfl⟩
  · rintro ⟨valid,meets,f,applied,rfl⟩
    have clean := parts.noProblem edits (R := R) applied
    have same := Applies.unique parts edits (parts.consistent edits clean) applied
    have audit := ((parts.mapContent f).audit_iff test specs).mpr
      ⟨by rw [issues_mapContent,valid],meets⟩
    simp [reviseMany,valid,clean,same,audit]

/-- Every requested path gets its replacement. Unrequested IDs keep their
content, including when another path aliases a requested asset. -/
theorem reviseMany_sound {updated : Assembly I S D}
    (ok : parts.reviseMany test edits specs = .ok updated) :
    updated.issues = [] ∧ (∀ s ∈ specs, updated.Meets test s) ∧
    (∀ e ∈ edits, ∃ x, parts.resolve e.target.root e.target.path = some x ∧
      updated.resolve e.target.root e.target.path = some {x with content := e.value}) ∧
    ∃ f : I → D → D, updated = parts.mapContent f ∧
      ∀ id, (∀ e ∈ edits, (parts.resolve e.target.root e.target.path).map Asset.id ≠ some id) →
        ∀ old, f id old = old := by
  obtain ⟨valid,meets,f,applied,rfl⟩ := (parts.reviseMany_iff test edits specs updated).mp ok
  refine ⟨by rw [issues_mapContent,valid],meets,?_,f,rfl,applied.2⟩
  intro e mem
  obtain ⟨x,hit,change⟩ := applied.1 e mem
  exact ⟨x,hit,by simp [resolve_mapContent,hit,change]⟩

/-- A replacement is visible through every path that resolves to the same asset. -/
theorem reviseMany_shared {updated : Assembly I S D}
    (ok : parts.reviseMany test edits specs = .ok updated)
    {e : ContentEdit I S D} (mem : e ∈ edits) {asset other : Asset I D}
    (source : parts.resolve e.target.root e.target.path = some asset)
    {root : I} {path : List S} (aliasPath : parts.resolve root path = some other)
    (same : other.id = asset.id) :
    updated.resolve root path = some {other with content := e.value} := by
  obtain ⟨_,_,f,applied,rfl⟩ := (parts.reviseMany_iff test edits specs updated).mp ok
  obtain ⟨x,hit,change⟩ := applied.1 e mem
  rw [source] at hit
  cases hit
  simp [resolve_mapContent,aliasPath,same,change]

/-- Reordering or repeating edits and checks preserves every successful result.
The first diagnostic for an invalid batch can depend on input order. -/
theorem reviseMany_congr {others : List (ContentEdit I S D)} {checks : List (MountSpec I S R)}
    (sameEdits : ∀ e, e ∈ edits ↔ e ∈ others) (sameChecks : ∀ s, s ∈ specs ↔ s ∈ checks)
    (updated : Assembly I S D) :
    parts.reviseMany test edits specs = .ok updated ↔
      parts.reviseMany test others checks = .ok updated := by
  simp only [reviseMany_iff,Applies,sameEdits,sameChecks]

/-- Reapplying a successful replacement batch leaves its result unchanged. -/
theorem reviseMany_idempotent {updated : Assembly I S D}
    (ok : parts.reviseMany test edits specs = .ok updated) :
    updated.reviseMany test edits specs = .ok updated := by
  obtain ⟨clean,meets,applied,_⟩ := parts.reviseMany_sound test edits specs ok
  obtain ⟨_,_,f,assign,rfl⟩ := (parts.reviseMany_iff test edits specs updated).mp ok
  refine ((parts.mapContent f).reviseMany_iff test edits specs _).mpr
    ⟨clean,meets,f,⟨?_,?_⟩,?_⟩
  · intro e mem
    obtain ⟨x,hit,h⟩ := applied e mem
    obtain ⟨y,hy,change⟩ := assign.1 e mem
    rw [hit] at hy
    cases hy
    exact ⟨_,h,change⟩
  · intro id unused
    apply assign.2
    intro e mem
    have h := unused e mem
    rw [resolve_mapContent] at h
    simpa [Function.comp_def] using h
  · have twice (id : I) (old : D) : f id (f id old) = f id old := by
      by_cases unused : ∀ e ∈ edits,
          (parts.resolve e.target.root e.target.path).map Asset.id ≠ some id
      · exact assign.2 id unused _
      · simp at unused
        obtain ⟨e,mem,hit⟩ := unused
        obtain ⟨x,hx,change⟩ := assign.1 e mem
        simp [hx] at hit
        rw [← hit,change,change]
    simp [mapContent,Function.comp_def,twice]

omit [DecidableEq D] in
theorem ids_nodup (clean : parts.issues = []) : (parts.map (·.asset.id)).Nodup := by
  have empty : ((parts.map (·.asset.id)).eraseDups.filter
      (fun i => (parts.map (·.asset.id)).count i > 1)) = [] := by
    unfold issues at clean
    dsimp only at clean
    split at clean <;> simp only [List.append_eq_nil_iff,List.map_eq_nil_iff] at clean
    · exact clean.1
    · simp at clean
  rw [List.nodup_iff_count_of_mem]
  intro id mem
  have h := List.filter_eq_nil_iff.mp empty id (List.mem_eraseDups.mpr mem)
  have pos := List.count_pos_iff.mpr mem
  simp at h
  omega

omit [DecidableEq D] [DecidableEq S] in
private theorem findMember (unique : (parts.map (·.asset.id)).Nodup)
    (p : Part I S D) (mem : p ∈ parts) : parts.findPart p.asset.id = some p := by
  induction parts with
  | nil => contradiction
  | cons q qs ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [findPart]
    · have ne : q.asset.id ≠ p.asset.id := fun eq =>
        unique.1 (eq.symm ▸ List.mem_map_of_mem (f := fun r => r.asset.id) tail)
      simpa [findPart,ne] using ih unique.2 tail

variable (target : Assembly I S D)

private def difference? (source dest : I → Option (Part I S D)) (id : I) : Option D := do
  let before ← source id
  let after ← dest id
  if before.asset.content = after.asset.content then none else some after.asset.content

private def replacement? := difference? parts.findPart target.findPart

/-- List changed payloads for IDs shared by both assemblies, in source order.
Direct ID paths avoid repeating a replacement for every alias. -/
def contentDiff : List (ContentEdit I S D) :=
  parts.filterMap fun p =>
    (parts.replacement? target p.asset.id).map fun value => ⟨⟨p.asset.id,[]⟩,value⟩

private def diffBy (ids : List I) (source dest : I → Option (Part I S D)) :
    List (ContentEdit I S D) :=
  ids.filterMap fun i => (difference? source dest i).map fun value => ⟨⟨i,[]⟩,value⟩

/-- Compare previews in source order using their existing indexes. -/
def AuditPlan.contentDiff (source dest : AuditPlan I S D) :=
  diffBy source.ids source.index.findPart dest.index.findPart

/-- Compare two lists using only part IDs as hash keys. No slot index or
structural audit is needed for a payload comparison. -/
def contentDiffIndexed [Hashable I] : List (ContentEdit I S D) :=
  let table := Internal.firstTable (fun p : Part I S D => p.asset.id) id
  let source := table parts
  let dest := table target
  diffBy (parts.map (·.asset.id)) (fun i => source[i]?) (fun i => dest[i]?)

@[simp] theorem prepareAudit_contentDiff [Hashable I] [Hashable S] :
    parts.prepareAudit.contentDiff target.prepareAudit = parts.contentDiff target := by
  have lookup (a : Assembly I S D) : a.prepareAudit.index.findPart = a.findPart :=
    funext a.index_findPart
  unfold AuditPlan.contentDiff
  rw [lookup,lookup]
  simp only [prepareAudit,diffBy,List.filterMap_map,Function.comp_def,contentDiff,replacement?]

omit [DecidableEq S] in
@[simp] theorem contentDiffIndexed_eq [Hashable I] :
    parts.contentDiffIndexed target = parts.contentDiff target := by
  simp only [contentDiffIndexed,diffBy,Internal.firstTable_eq,Option.map_id,
    List.filterMap_map,Function.comp_def,contentDiff,replacement?]
  rfl

omit [DecidableEq S] in
theorem mem_contentDiff (e : ContentEdit I S D) :
    e ∈ parts.contentDiff target ↔
      e.target.path = [] ∧ ∃ p q, parts.findPart e.target.root = some p ∧
        target.findPart e.target.root = some q ∧ p.asset.content ≠ q.asset.content ∧
        e.value = q.asset.content := by
  obtain ⟨⟨id,path⟩,value⟩ := e
  have change : parts.replacement? target id = some value ↔
      ∃ p q, parts.findPart id = some p ∧ target.findPart id = some q ∧
        p.asset.content ≠ q.asset.content ∧ value = q.asset.content := by
    cases h : parts.findPart id <;> cases g : target.findPart id <;>
      simp [replacement?,difference?,h,g]
    exact fun _ => eq_comm
  simp only [contentDiff,List.mem_filterMap,Option.map_eq_some_iff,ContentEdit.mk.injEq,
    MountPath.mk.injEq,← change]
  constructor
  · rintro ⟨p,_,v,h,⟨rfl,rfl⟩,rfl⟩
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    obtain ⟨p,_,found,_⟩ := change.mp h
    have eq : p.asset.id = id := by simpa using List.find?_some found
    exact ⟨p,List.mem_of_find?_eq_some found,value,by rw [eq]; exact h,⟨eq,rfl⟩,rfl⟩

theorem contentDiff_nodup (clean : parts.issues = []) :
    ((parts.contentDiff target).map (·.target.root)).Nodup := by
  have ids := parts.ids_nodup clean
  rw [List.Nodup,List.pairwise_map] at ids ⊢
  refine List.Pairwise.filterMap _ ?_ ids
  intro p q ne x hx y hy
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact ne

private def patch (id : I) (old : D) := (parts.replacement? target id).getD old

private theorem applies_diff (clean : parts.issues = []) :
    parts.Applies (parts.contentDiff target) (parts.patch target) := by
  constructor
  · intro e mem
    obtain ⟨p,hp,h⟩ := List.mem_filterMap.mp mem
    obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp h
    have found := parts.findMember (parts.ids_nodup clean) p hp
    exact ⟨p.asset,by simp [resolve,found],by simp [patch,hit]⟩
  · intro id unused old
    unfold patch
    cases h : parts.replacement? target id with
    | none => rfl
    | some v =>
      cases hp : parts.findPart id with
      | none => simp [replacement?,difference?,hp] at h
      | some p =>
        have eq : p.asset.id = id := by simpa using List.find?_some hp
        apply False.elim
        apply unused ⟨⟨id,[]⟩,v⟩ (List.mem_filterMap.mpr ⟨p,List.mem_of_find?_eq_some hp,?_⟩)
        · simp [resolve,hp,eq]
        · simp [eq,h]

omit [DecidableEq S] in
private theorem patch_at {p q : Part I S D} (before : parts.findPart p.asset.id = some p)
    (after : target.findPart p.asset.id = some q) :
    parts.patch target p.asset.id p.asset.content = q.asset.content := by
  simp [patch,replacement?,difference?,before,after]
  split <;> simp_all

/-- Replaying the difference from a successful batch reproduces the result. -/
theorem reviseMany_replay {updated : Assembly I S D}
    (ok : parts.reviseMany test edits specs = .ok updated) :
    parts.reviseMany test (parts.contentDiff updated) specs = .ok updated := by
  obtain ⟨clean,meets,f,_,rfl⟩ := (parts.reviseMany_iff test edits specs updated).mp ok
  refine (parts.reviseMany_iff test _ _ _).mpr
    ⟨clean,meets,_,parts.applies_diff _ clean,?_⟩
  apply List.map_congr_left
  intro p hp
  have found := parts.findMember (parts.ids_nodup clean) p hp
  have after := parts.findPart_mapContent f p.asset.id
  rw [found,Option.map_some] at after
  have eq := parts.patch_at _ found after
  simp only [eq]

/-- The reverse difference restores the original assembly. Supply requirements
for the restored version, which may differ from those of the edited version. -/
theorem reviseMany_undo {updated : Assembly I S D}
    (ok : parts.reviseMany test edits specs = .ok updated)
    (original : List (MountSpec I S R)) (passes : parts.audit test original = []) :
    updated.reviseMany test (updated.contentDiff parts) original = .ok parts := by
  obtain ⟨clean,_,f,_,rfl⟩ := (parts.reviseMany_iff test edits specs updated).mp ok
  have valid := (parts.issues_mapContent f).trans clean
  refine (reviseMany_iff _ _ _ _ _).mpr
    ⟨valid,((parts.audit_iff test original).mp passes).2,_,
      (parts.mapContent f).applies_diff parts valid,?_⟩
  unfold mapContent
  rw [List.map_map]
  refine (List.map_id parts).symm.trans (List.map_congr_left ?_)
  intro p hp
  have before := parts.findMember (parts.ids_nodup clean) p hp
  have after := parts.findPart_mapContent f p.asset.id
  rw [before,Option.map_some] at after
  have eq := (parts.mapContent f).patch_at parts (p := {p with asset := {p.asset with content := f p.asset.id p.asset.content}}) after before
  dsimp only [Function.comp_apply,id_eq]
  dsimp only [mapContent] at eq
  rw [eq]

/-- Undo a checked preview directly against the original plan. The supplied
requirements describe the restored version. -/
theorem AuditPlan.reviseMany_undo [Hashable I] [Hashable S] {preview : AuditPlan I S D}
    (ok : parts.prepareAudit.reviseMany test edits specs = .ok preview)
    (original : List (MountSpec I S R)) (passes : parts.prepareAudit.audit test original = []) :
    preview.reviseMany test (preview.contentDiff parts.prepareAudit) original =
      .ok parts.prepareAudit := by
  rw [prepareAudit_audit] at passes
  rw [prepareAudit_reviseMany] at ok
  cases h : parts.reviseMany test edits specs with
  | error => simp [h,Except.map] at ok
  | ok updated =>
    simp only [h,Except.map,Except.ok.injEq] at ok
    subst preview
    rw [prepareAudit_contentDiff,prepareAudit_reviseMany,
      parts.reviseMany_undo test edits specs h original passes]
    rfl

end Assembly

/-- One entry per output part. A source ID omitted from the output disappears. -/
inductive PartEdit (I S D : Type) where
  | keep (id : I)
  | relink (id : I) (children : List (Mount S I))
  | put (part : Part I S D)
  deriving Repr, DecidableEq

inductive PatchIssue (I S R : Type) where
  | invalidSource (errors : List (AssetIssue I S))
  | missingSource (id : I)
  | rejected (errors : List (MountIssue I S R))
  deriving Repr, DecidableEq

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (test : R → Asset I D → Bool)

private def expandWith (lookup : I → Option (Part I S D)) : PartEdit I S D → Except I (Part I S D)
  | .put p => .ok p
  | .keep id =>
    match lookup id with
    | none => .error id
    | some p => .ok p
  | .relink id children =>
    match lookup id with
    | none => .error id
    | some p => .ok {p with children}

private def expandPart := expandWith parts.findPart

private def applyWith {X : Type} (prepare : Assembly I S D → X)
    (check : X → List (MountIssue I S R)) (errors : List (AssetIssue I S))
    (expand : PartEdit I S D → Except I (Part I S D))
    (patch : List (PartEdit I S D)) : Except (PatchIssue I S R) X :=
  match errors with
  | err :: rest => .error (.invalidSource (err :: rest))
  | [] =>
    match patch.mapM expand with
    | .error id => .error (.missingSource id)
    | .ok output =>
      let result := prepare output
      match check result with
      | [] => .ok result
      | err :: rest => .error (.rejected (err :: rest))

/-- Read references from the source, then validate the complete output.
Entries follow output order, so a child can precede or follow its parent. -/
def applyPatch (patch : List (PartEdit I S D)) (specs : List (MountSpec I S R)) :=
  applyWith id (fun a => a.audit test specs) parts.issues parts.expandPart patch

/-- Reuse source checks and lookups. Always audit the newly linked assembly. -/
def AuditPlan.applyPatch (plan : AuditPlan I S D) (accept : R → Asset I D → Bool)
    (patch : List (PartEdit I S D)) (specs : List (MountSpec I S R)) :=
  applyWith id (fun a => a.audit accept specs) plan.errors (expandWith plan.index.findPart) patch

@[simp] theorem prepareAudit_applyPatch [Hashable I] [Hashable S]
    (patch : List (PartEdit I S D)) (specs : List (MountSpec I S R)) :
    parts.prepareAudit.applyPatch test patch specs = parts.applyPatch test patch specs := by
  unfold AuditPlan.applyPatch
  rw [prepareAudit_errors,show parts.prepareAudit.index = parts.index from rfl]
  rw [show parts.index.findPart = parts.findPart from funext parts.index_findPart]
  rfl

/-- Build and audit the new index once, then retain it for subsequent edits. -/
def AuditPlan.previewPatch [Hashable I] [Hashable S] (plan : AuditPlan I S D)
    (accept : R → Asset I D → Bool) (entries : List (PartEdit I S D))
    (checks : List (MountSpec I S R)) :=
  applyWith (fun a => a.prepareAudit) (fun next => next.audit accept checks)
    plan.errors (expandWith plan.index.findPart) entries

@[simp] theorem prepareAudit_previewPatch [Hashable I] [Hashable S]
    (patch : List (PartEdit I S D)) (specs : List (MountSpec I S R)) :
    parts.prepareAudit.previewPatch test patch specs =
      (parts.applyPatch test patch specs).map (fun a => a.prepareAudit) := by
  unfold AuditPlan.previewPatch
  rw [prepareAudit_errors,show parts.prepareAudit.index = parts.index from rfl,
    show parts.index.findPart = parts.findPart from funext parts.index_findPart]
  unfold applyPatch applyWith expandPart
  simp only [prepareAudit_audit,id_eq]
  split
  · rfl
  split
  · rfl
  split <;> rfl

private theorem applied_iff (patch : List (PartEdit I S D)) (specs : List (MountSpec I S R))
    (target : Assembly I S D) :
    parts.applyPatch test patch specs = .ok target ↔ parts.issues = [] ∧
      patch.mapM parts.expandPart = .ok target ∧ target.audit test specs = [] := by
  unfold applyPatch applyWith
  cases parts.issues with
  | cons => simp
  | nil =>
    cases patch.mapM parts.expandPart with
    | error => simp
    | ok result =>
      cases h : Assembly.audit result test specs <;> simp <;> grind

theorem applyPatch_sound {patch : List (PartEdit I S D)} {specs : List (MountSpec I S R)}
    {target : Assembly I S D} (hit : parts.applyPatch test patch specs = .ok target) :
    parts.issues = [] ∧ target.issues = [] ∧ ∀ s ∈ specs, target.Meets test s := by
  obtain ⟨clean,_,ok⟩ := (parts.applied_iff test patch specs target).mp hit
  exact ⟨clean,(target.audit_iff test specs).mp ok⟩

variable [DecidableEq D]

private def encodeWith (lookup : I → Option (Part I S D)) (p : Part I S D) : PartEdit I S D :=
  match lookup p.asset.id with
  | none => .put p
  | some old =>
    if old.asset ≠ p.asset then .put p
    else if old.children = p.children then .keep p.asset.id
    else .relink p.asset.id p.children

private def encodePart := encodeWith parts.findPart

/-- Describe the complete target, including its order, mount links and asset intent. -/
def partDiff (target : Assembly I S D) := target.map parts.encodePart

/-- Generate patches for multiple target layouts using one source index. -/
def Index.partDiff (idx : Index I S D) (target : Assembly I S D) :=
  target.map (encodeWith idx.findPart)

@[simp] theorem index_partDiff [Hashable I] [Hashable S] (target : Assembly I S D) :
    parts.index.partDiff target = parts.partDiff target := by
  unfold Index.partDiff
  rw [show parts.index.findPart = parts.findPart from funext parts.index_findPart]
  rfl

private theorem expand_encode (p : Part I S D) :
    parts.expandPart (parts.encodePart p) = .ok p := by
  unfold encodePart encodeWith
  cases h : parts.findPart p.asset.id with
  | none => rfl
  | some old =>
    dsimp only
    split
    · rfl
    rename_i same
    have eq : old.asset = p.asset := by simpa using same
    split
    · rename_i children
      have equal : old = p := by cases old; cases p; simp_all
      subst old
      simp [expandPart,expandWith,h]
    · simp [expandPart,expandWith,h,eq]

private theorem expand_diff (target : Assembly I S D) :
    (parts.partDiff target).mapM parts.expandPart = .ok target := by
  induction target with
  | nil => rfl
  | cons p ps ih =>
    simp only [partDiff,List.map_cons,List.mapM_cons,expand_encode] at ih ⊢
    rw [ih]; rfl

theorem applyPatch_partDiff (target : Assembly I S D) (specs : List (MountSpec I S R)) :
    parts.applyPatch test (parts.partDiff target) specs = .ok target ↔
      parts.issues = [] ∧ target.audit test specs = [] := by
  rw [applied_iff,expand_diff]
  simp

/-- Reverse a successful structural preview, including removals and reordering.
The restoration requirements apply to the original assembly. -/
theorem AuditPlan.previewPatch_undo [Hashable I] [Hashable S]
    {patch : List (PartEdit I S D)} {checks : List (MountSpec I S R)}
    {preview : AuditPlan I S D}
    (ok : parts.prepareAudit.previewPatch test patch checks = .ok preview)
    (original : List (MountSpec I S R)) (passes : parts.prepareAudit.audit test original = []) :
    preview.previewPatch test (preview.index.partDiff parts) original = .ok parts.prepareAudit := by
  rw [prepareAudit_previewPatch] at ok
  rw [prepareAudit_audit] at passes
  cases h : parts.applyPatch test patch checks with
  | error => simp [h,Except.map] at ok
  | ok updated =>
    simp only [h,Except.map,Except.ok.injEq] at ok
    subst preview
    have valid := (parts.applyPatch_sound test h).2.1
    rw [show updated.prepareAudit.index = updated.index from rfl,index_partDiff,
      prepareAudit_previewPatch,(updated.applyPatch_partDiff test parts original).mpr ⟨valid,passes⟩]
    rfl

/-- Count complete part payloads, excluding references and link-only changes. -/
def payloadCount (patch : List (PartEdit I S D)) :=
  patch.countP fun entry => match entry with | .put _ => true | _ => false

private theorem encoded_le (entry : PartEdit I S D) (p : Part I S D)
    (ok : parts.expandPart entry = .ok p) :
    payloadCount [parts.encodePart p] ≤ payloadCount [entry] := by
  cases entry with
  | put q => simp [payloadCount,List.countP_cons]; grind
  | keep id =>
    unfold expandPart expandWith at ok
    cases h : parts.findPart id <;> simp [h] at ok
    subst p
    have same : _ := List.find?_some h
    simp at same
    simp [encodePart,encodeWith,same,h,payloadCount]
  | relink id children =>
    unfold expandPart expandWith at ok
    cases h : parts.findPart id <;> simp [h] at ok
    subst p
    have same : _ := List.find?_some h
    simp at same
    simp [encodePart,encodeWith,same,h,payloadCount]
    grind

private theorem payload_minimum (patch : List (PartEdit I S D)) (target : Assembly I S D)
    (ok : patch.mapM parts.expandPart = .ok target) :
    payloadCount (parts.partDiff target) ≤ payloadCount patch := by
  induction patch generalizing target with
  | nil =>
    change Except.ok [] = _ at ok
    cases ok
    exact Nat.le_refl _
  | cons entry tail ih =>
    rw [List.mapM_cons] at ok
    cases head : parts.expandPart entry with
    | error => rw [head] at ok; contradiction
    | ok p =>
      cases rest : tail.mapM parts.expandPart with
      | error => rw [head,rest] at ok; contradiction
      | ok ps =>
        rw [head,rest] at ok
        change Except.ok (p :: ps) = _ at ok
        cases ok
        have a := parts.encoded_le entry p head
        have b := ih _ rest
        simp only [payloadCount,partDiff,List.map_cons,List.countP_cons,List.countP_nil] at a b ⊢
        omega

/-- Among successful patches producing the same target, the generated one
uses the fewest complete payloads. -/
theorem partDiff_minimal {patch : List (PartEdit I S D)} {specs : List (MountSpec I S R)}
    {target : Assembly I S D} (hit : parts.applyPatch test patch specs = .ok target) :
    payloadCount (parts.partDiff target) ≤ payloadCount patch :=
  parts.payload_minimum patch target ((parts.applied_iff test patch specs target).mp hit).2.1

end Assembly

/-- A patch can fail on its own or depend on a source value that changed. -/
inductive ReplayIssue (I S D R : Type) where
  | stale (entries : List (PartEdit I S D))
  | failed (issue : PatchIssue I S R)
  deriving Repr, DecidableEq

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S] [DecidableEq D]
  (current : Assembly I S D) (test : R → Asset I D → Bool)
  (base : Assembly I S D) (patch : List (PartEdit I S D)) (specs : List (MountSpec I S R))

private def conflictsWith (now prior : PartEdit I S D → Except I (Part I S D)) :=
  patch.filter fun entry => (now entry).toOption != (prior entry).toOption

/-- Report every entry whose output depends on a changed source value.
A relink replaces the old children and therefore only reads the asset. -/
def patchConflicts : List (PartEdit I S D) :=
  conflictsWith patch current.expandPart base.expandPart

def Index.patchConflicts (now prior : Index I S D) (entries : List (PartEdit I S D)) :=
  conflictsWith entries (expandWith now.findPart) (expandWith prior.findPart)

@[simp] theorem index_patchConflicts [Hashable I] [Hashable S] :
    current.index.patchConflicts base.index patch = current.patchConflicts base patch := by
  unfold Index.patchConflicts
  rw [show current.index.findPart = current.findPart from funext current.index_findPart,
    show base.index.findPart = base.findPart from funext base.index_findPart]
  rfl

private def replayWith {X : Type} (stale : List (PartEdit I S D))
    (apply : Unit → Except (PatchIssue I S R) X) : Except (ReplayIssue I S D R) X :=
  match stale with
  | e :: es => .error (.stale (e :: es))
  | [] =>
    match apply () with
    | .error issue => .error (.failed issue)
    | .ok result => .ok result

/-- Compare the source dependencies before applying a patch. Changes to
omitted parts and overwritten fields are discarded by the patch. -/
def applyPatchFrom : Except (ReplayIssue I S D R) (Assembly I S D) :=
  replayWith (current.patchConflicts base patch) fun _ => current.applyPatch test patch specs

/-- Compare indexed dependencies before expanding a patch against the current plan. -/
def AuditPlan.applyPatchFrom (plan : AuditPlan I S D) (accept : R → Asset I D → Bool)
    (prior : Index I S D) (entries : List (PartEdit I S D)) (checks : List (MountSpec I S R)) :=
  replayWith (plan.index.patchConflicts prior entries) fun _ => plan.applyPatch accept entries checks

@[simp] theorem prepareAudit_applyPatchFrom [Hashable I] [Hashable S] :
    current.prepareAudit.applyPatchFrom test base.index patch specs =
      current.applyPatchFrom test base patch specs := by
  unfold AuditPlan.applyPatchFrom
  rw [show current.prepareAudit.index = current.index from rfl,index_patchConflicts]
  simp only [prepareAudit_applyPatch,applyPatchFrom]

/-- Check dependencies against the original index before preparing a new layout. -/
def AuditPlan.previewPatchFrom [Hashable I] [Hashable S] (plan : AuditPlan I S D)
    (accept : R → Asset I D → Bool) (prior : Index I S D)
    (entries : List (PartEdit I S D)) (checks : List (MountSpec I S R)) :=
  replayWith (plan.index.patchConflicts prior entries) fun _ =>
    plan.previewPatch accept entries checks

@[simp] theorem prepareAudit_previewPatchFrom [Hashable I] [Hashable S] :
    current.prepareAudit.previewPatchFrom test base.index patch specs =
      (current.applyPatchFrom test base patch specs).map (fun a => a.prepareAudit) := by
  unfold AuditPlan.previewPatchFrom
  rw [show current.prepareAudit.index = current.index from rfl,index_patchConflicts]
  simp only [prepareAudit_previewPatch,applyPatchFrom,replayWith]
  cases current.patchConflicts base patch <;> cases current.applyPatch test patch specs <;> rfl

private theorem same_expansion {target : Assembly I S D}
    (built : patch.mapM base.expandPart = .ok target) :
    current.patchConflicts base patch = [] ↔ patch.mapM current.expandPart = .ok target := by
  induction patch generalizing target with
  | nil =>
    change Except.ok [] = _ at built
    cases built
    exact iff_of_true rfl rfl
  | cons entry tail ih =>
    rw [List.mapM_cons] at built ⊢
    cases hb : base.expandPart entry with
    | error => rw [hb] at built; contradiction
    | ok p =>
      cases ht : tail.mapM base.expandPart with
      | error => rw [hb,ht] at built; contradiction
      | ok ps =>
        rw [hb,ht] at built
        change Except.ok (p :: ps) = _ at built
        cases built
        have rest := ih ht
        simp only [patchConflicts,conflictsWith,List.filter_eq_nil_iff,List.forall_mem_cons,
          bne_iff_ne,Decidable.not_not] at rest ⊢
        rw [rest,hb]
        cases current.expandPart entry <;> cases tail.mapM current.expandPart <;>
          simp [Except.toOption,bind,Except.bind,pure,Except.pure]

/-- For a patch that worked on its base, a valid current source reproduces
the same result exactly when none of the patch entries changed meaning. -/
theorem patchConflicts_iff {target : Assembly I S D}
    (original : base.applyPatch test patch specs = .ok target)
    (clean : current.issues = []) :
    current.patchConflicts base patch = [] ↔ current.applyPatch test patch specs = .ok target := by
  obtain ⟨_,built,passes⟩ := (base.applied_iff test patch specs target).mp original
  rw [current.same_expansion base patch built,current.applied_iff,clean,passes]
  simp

theorem applyPatchFrom_iff (target : Assembly I S D) :
    current.applyPatchFrom test base patch specs = .ok target ↔
      current.patchConflicts base patch = [] ∧ current.applyPatch test patch specs = .ok target := by
  unfold applyPatchFrom replayWith
  cases current.patchConflicts base patch <;> cases current.applyPatch test patch specs <;> simp

theorem applyPatchFrom_exact {target result : Assembly I S D}
    (original : base.applyPatch test patch specs = .ok target)
    (hit : current.applyPatchFrom test base patch specs = .ok result) :
    result = target := by
  obtain ⟨same,ok⟩ := (current.applyPatchFrom_iff test base patch specs result).mp hit
  have clean := (current.applyPatch_sound test ok).1
  exact Except.ok.inj (ok.symm.trans ((current.patchConflicts_iff test base patch specs
    original clean).mp same))

end Assembly
/-- A local edit can fail on the source, the requested path or the resulting catalog. -/
inductive ForkIssue (I S R : Type) where
  | invalidSource (errors : List (AssetIssue I S))
  | unresolved (failure : PathFailure I S)
  | rejected (errors : List (MountIssue I S R))
  deriving Repr, DecidableEq

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (edit : D → D)

private def redirect (links : List (Mount S I)) (slot : S) (next : I) :=
  links.map fun m => if m.slot = slot then {m with child := next} else m

private def copyBranch (root fresh : I) :
    List (S × I) → Except (PathFailure I S) (Assembly I S D)
  | [] =>
    match parts.findPart root with
    | none => .error (.missingPart root)
    | some p => .ok [{p with asset := p.asset.variant fresh edit}]
  | (slot,next) :: rest => do
    let some p := parts.findPart root | throw (.missingPart root)
    let some child := parts.child root slot | throw (.missingSlot root slot)
    let copies ← copyBranch child next rest
    return ⟨{p.asset with id := fresh},redirect p.children slot next⟩ :: copies

variable (test : R → Asset I D → Bool) (root fresh : I) (route : List (S × I))
  (specs : List (MountSpec I S R))

/-- Append a new root and a copy of each part along the route. Each pair names
a slot and the new child ID. Edit only the final copy and share all side branches. -/
def forkAt (accept : R → Asset I D → Bool) (source newRoot : I) (steps : List (S × I))
    (change : D → D) (checks : List (MountSpec I S R)) :
    Except (ForkIssue I S R) (Assembly I S D) :=
  match parts.issues with
  | e :: es => .error (.invalidSource (e :: es))
  | [] =>
    match parts.copyBranch change source newRoot steps with
    | .error failure => .error (.unresolved failure)
    | .ok branch =>
      let result : Assembly I S D := parts ++ branch
      match result.audit accept checks with
      | e :: es => .error (.rejected (e :: es))
      | [] => .ok result

-- Accumulate the copied ancestors in reverse so deep paths need no return stack.
private def Index.copyRev (idx : Index I S D) (change : D → D)
    (source newRoot : I) (acc : Assembly I S D) :
    List (S × I) → Except (PathFailure I S) (Assembly I S D)
  | [] =>
    match idx.findPart source with
    | none => .error (.missingPart source)
    | some p => .ok ({p with asset := p.asset.variant newRoot change} :: acc).reverse
  | (slot,next) :: rest =>
    match idx.findPart source with
    | none => .error (.missingPart source)
    | some p =>
      match idx.child source slot with
      | none => .error (.missingSlot source slot)
      | some child =>
        let copy := Part.mk {p.asset with id := newRoot} (redirect p.children slot next)
        idx.copyRev change child next (copy :: acc) rest

private theorem index_copyRev [Hashable I] [Hashable S] (acc : Assembly I S D) :
    parts.index.copyRev edit root fresh acc route =
      (parts.copyBranch edit root fresh route).map (fun branch => acc.reverse ++ branch) := by
  induction route generalizing root fresh acc with
  | nil =>
    rw [Index.copyRev,copyBranch,index_findPart]
    cases parts.findPart root <;> simp [Except.map,List.reverse_cons]
  | cons pair tail ih =>
    obtain ⟨slot,next⟩ := pair
    rw [Index.copyRev,copyBranch,index_findPart]
    cases parts.findPart root with
    | none => rfl
    | some p =>
      simp only [index_child]
      cases parts.child root slot with
      | none => rfl
      | some child =>
        simp only [ih]
        cases parts.copyBranch edit child next tail <;>
          simp [Except.map,bind,Except.bind,pure,Except.pure,List.reverse_cons]

/-- Copy one placement using the source index. The combined catalog gets a
fresh index only after the complete route resolves. -/
def AuditPlan.forkAt [Hashable I] [Hashable S] (plan : AuditPlan I S D)
    (accept : R → Asset I D → Bool) (source newRoot : I) (steps : List (S × I))
    (change : D → D) (checks : List (MountSpec I S R)) :
    Except (ForkIssue I S R) (AuditPlan I S D) :=
  match plan.errors with
  | e :: es => .error (.invalidSource (e :: es))
  | [] =>
    match plan.index.copyRev change source newRoot [] steps with
    | .error failure => .error (.unresolved failure)
    | .ok branch =>
      let result := Assembly.prepareAudit (plan.materialize ++ branch)
      match result.audit accept checks with
      | e :: es => .error (.rejected (e :: es))
      | [] => .ok result

@[simp] theorem prepareAudit_forkAt [Hashable I] [Hashable S] :
    parts.prepareAudit.forkAt test root fresh route edit specs =
      (parts.forkAt test root fresh route edit specs).map (fun a => a.prepareAudit) := by
  unfold AuditPlan.forkAt forkAt
  rw [prepareAudit_errors,show parts.prepareAudit.index = parts.index from rfl,index_copyRev]
  cases parts.issues with
  | cons => rfl
  | nil =>
    cases parts.copyBranch edit root fresh route with
    | error => rfl
    | ok branch =>
      simp only [Except.map,List.reverse_nil,List.nil_append,prepareAudit_materialize,
        prepareAudit_audit]
      split <;> rfl

private theorem fork_result {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out) :
    ∃ branch, parts.copyBranch edit root fresh route = .ok branch ∧
      out = parts ++ branch ∧ out.audit test specs = [] ∧ parts.issues = [] := by
  unfold forkAt at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  dsimp only at ok
  split at ok
  · contradiction
  cases ok
  exact ⟨_,by assumption,rfl,by assumption,by assumption⟩

private theorem follow (i : I) (s : S) (tail : List S) :
    parts.resolve i (s :: tail) = (parts.child i s).bind (fun j => parts.resolve j tail) := by
  simp [resolve,List.foldlM_cons,Option.bind_assoc]

/-- A valid catalog contains the target of every resolved child link. -/
theorem findPart_of_child (valid : parts.issues = []) {parent childId : I} {slot : S}
    (link : parts.child parent slot = some childId) : ∃ p, parts.findPart childId = some p := by
  unfold child at link
  cases hp : parts.findPart parent with
  | none => simp [hp] at link
  | some p =>
    cases hm : p.children.find? (fun l => l.slot == slot) with
    | none => simp [hp,hm] at link
    | some m =>
      simp [hp,hm] at link
      subst childId
      have mem := List.mem_of_find?_eq_some hp
      have mount := List.mem_of_find?_eq_some hm
      have found : m.child ∈ parts.map (·.asset.id) := by
        apply Classical.byContradiction
        intro miss
        unfold issues at valid
        dsimp only at valid
        split at valid <;> simp only [List.append_eq_nil_iff,List.flatMap_eq_nil_iff] at valid
        · have noMissing := (valid.2 p mem).2
          have absent := List.filterMap_eq_nil_iff.mp noMissing m mount
          simp [miss] at absent
        · simp at valid
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp found
      exact ⟨q,eq ▸ parts.findMember (parts.ids_nodup valid) q hq⟩

/-- Appending parts cannot add a path below an existing valid root, even
when a query ends at a missing slot. -/
theorem resolve_append_parts (valid : parts.issues = []) (extra : Assembly I S D)
    {i : I} {p : Part I S D} (found : parts.findPart i = some p) (path : List S) :
    Assembly.resolve (parts ++ extra) i path = parts.resolve i path := by
  induction path generalizing i p with
  | nil =>
    unfold findPart at found
    simp [resolve,findPart,List.find?_append,found]
  | cons s tail ih =>
    have same : Assembly.child (parts ++ extra) i s = parts.child i s := by
      unfold findPart at found
      simp [child,findPart,List.find?_append,found]
    rw [follow,follow,same]
    cases h : parts.child i s with
    | none => rfl
    | some j =>
      obtain ⟨q,hq⟩ := parts.findPart_of_child valid h
      exact ih hq

omit [DecidableEq I] in
private theorem redirected (links : List (Mount S I)) (slot : S) (next : I)
    (m : Mount S I) (hit : links.find? (fun l => l.slot == slot) = some m) :
    (redirect links slot next).find? (fun l => l.slot == slot) = some {m with child := next} := by
  unfold redirect
  rw [List.find?_map]
  have eq : (fun l : Mount S I =>
      (if l.slot = slot then {l with child := next} else l).slot == slot) =
      (fun l => l.slot == slot) := by
    funext l
    split <;> rfl
  have same : m.slot = slot := by simpa using List.find?_some hit
  simp only [Function.comp_def,eq,hit,Option.map_some,same,↓reduceIte]

omit [DecidableEq I] in
private theorem otherSlot (links : List (Mount S I)) (slot nextSlot : S) (next : I)
    (ne : nextSlot ≠ slot) :
    (redirect links slot next).find? (fun l => l.slot == nextSlot) =
      links.find? (fun l => l.slot == nextSlot) := by
  induction links with
  | nil => rfl
  | cons m ms ih =>
    simp only [redirect,List.map_cons,List.find?_cons] at ih ⊢
    by_cases h : m.slot = slot
    · simp [h,show (slot == nextSlot) = false by simp [Ne.symm ne],ih]
    · simp [h,ih]

private theorem copy_cons {slot : S} {next : I} {branch : Assembly I S D}
    (built : parts.copyBranch edit root fresh ((slot,next) :: route) = .ok branch) :
    ∃ p c rest, parts.findPart root = some p ∧ parts.child root slot = some c ∧
      parts.copyBranch edit c next route = .ok rest ∧
      branch = ⟨{p.asset with id := fresh},redirect p.children slot next⟩ :: rest := by
  rw [copyBranch] at built
  cases hp : parts.findPart root with
  | none => simp [hp,throw] at built
  | some p =>
    cases hc : parts.child root slot with
    | none => simp [hp,hc,throw] at built
    | some c =>
      cases hs : parts.copyBranch edit c next route with
      | error => simp [hp,hc,hs,bind,Except.bind] at built
      | ok rest =>
        simp [hp,hc,hs,bind,Except.bind,pure,Except.pure] at built
        exact ⟨p,c,rest,rfl,rfl,hs,built.symm⟩

private theorem copy_result {branch out : Assembly I S D}
    (built : parts.copyBranch edit root fresh route = .ok branch)
    (inside : branch ⊆ out) (valid : out.issues = [])
    (shared : ∀ i s j, parts.child i s = some j → ∀ path, out.resolve j path = parts.resolve j path) :
    (∃ a, parts.resolve root (route.map Prod.fst) = some a ∧
      out.resolve fresh (route.map Prod.fst) =
        some (a.variant (route.foldl (fun _ step => step.2) fresh) edit)) ∧
    ∀ path, ¬ path <+: route.map Prod.fst → out.resolve fresh path = parts.resolve root path := by
  have side (i j : I) (s : S) (xs : List S) (same : out.child j s = parts.child i s) :
      out.resolve j (s :: xs) = parts.resolve i (s :: xs) := by
    rw [follow,follow,same]
    cases h : parts.child i s with
    | none => rfl
    | some k => exact shared i s k h xs
  have lookup := out.findMember (out.ids_nodup valid)
  induction route generalizing root fresh branch with
  | nil =>
    rw [copyBranch] at built
    cases h : parts.findPart root <;> simp [h] at built
    subst branch
    rename_i p
    have got := lookup _ (inside (List.mem_cons_self ..))
    simp only [Asset.variant] at got
    refine ⟨⟨p.asset,?_,?_⟩,?_⟩
    · simp [resolve,h]
    · simp [resolve,got,Asset.variant]
    · intro path outside
      cases path with
      | nil => simp at outside
      | cons s xs => exact side root fresh s xs (by simp [child,got,h])
  | cons step tail ih =>
    obtain ⟨slot,next⟩ := step
    obtain ⟨p,c,rest,hp,hc,hs,rfl⟩ := parts.copy_cons edit root fresh tail built
    obtain ⟨⟨a,old,new⟩,others⟩ := ih c next hs (fun _ mem => inside (List.mem_cons_of_mem _ mem))
    have got := lookup _ (inside (List.mem_cons_self ..))
    dsimp only at got
    have link : out.child fresh slot = some next := by
      unfold child at hc ⊢
      rw [hp] at hc
      rw [got]
      cases hm : p.children.find? (fun l => l.slot == slot) with
      | none => simp [hm] at hc
      | some m => simp [redirected p.children slot next m hm]
    refine ⟨⟨a,by simp [follow,hc,old],by simp [follow,link,new]⟩,?_⟩
    intro path outside
    cases path with
    | nil => simp at outside
    | cons s xs =>
      by_cases eq : s = slot
      · subst s
        have shorter : ¬ xs <+: tail.map Prod.fst := by
          rintro ⟨suffix,h⟩
          exact outside ⟨suffix,by simp [h]⟩
        simp [follow,link,hc,others xs shorter]
      · exact side root fresh s xs (by simp [child,hp,got,otherSlot _ _ _ next eq])

private theorem fork_paths {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out) :
    (∃ a, parts.resolve root (route.map Prod.fst) = some a ∧
      out.resolve fresh (route.map Prod.fst) =
        some (a.variant (route.foldl (fun _ step => step.2) fresh) edit)) ∧
    ∀ path, ¬ path <+: route.map Prod.fst → out.resolve fresh path = parts.resolve root path := by
  obtain ⟨branch,built,rfl,passed,valid⟩ := parts.fork_result edit test root fresh route specs ok
  apply parts.copy_result edit root fresh route built (by intro x h; simp [h])
    ((audit_iff _ _ _).mp passed).1
  intro i s j link path
  obtain ⟨_,found⟩ := parts.findPart_of_child valid link
  exact parts.resolve_append_parts valid branch found path

/-- Paths outside the copied chain keep their exact lookup result, including
missing slots and descendants below the edited endpoint. -/
theorem forkAt_shared {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out)
    (path : List S) (outside : ¬ path <+: route.map Prod.fst) :
    out.resolve fresh path = parts.resolve root path :=
  (parts.fork_paths edit test root fresh route specs ok).2 path outside



/-- The edited endpoint retains its intent. The complete result passes every
supplied check, including checks on the original root. -/
theorem forkAt_sound {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out) :
    out.audit test specs = [] ∧
      ∃ a, parts.resolve root (route.map Prod.fst) = some a ∧
        out.resolve fresh (route.map Prod.fst) =
          some (a.variant (route.foldl (fun _ step => step.2) fresh) edit) := by
  have paths := parts.fork_paths edit test root fresh route specs ok
  obtain ⟨_,_,_,passed,_⟩ := parts.fork_result edit test root fresh route specs ok
  exact ⟨passed,paths.1⟩

private theorem copy_ids {branch : Assembly I S D}
    (built : parts.copyBranch edit root fresh route = .ok branch) :
    branch.map (·.asset.id) = fresh :: route.map Prod.snd := by
  induction route generalizing root fresh branch with
  | nil =>
    rw [copyBranch] at built
    cases h : parts.findPart root <;> simp [h] at built
    subst branch
    rfl
  | cons step tail ih =>
    obtain ⟨slot,next⟩ := step
    obtain ⟨p,c,rest,hp,hc,hs,rfl⟩ := parts.copy_cons edit root fresh tail built
    simp [ih c next hs]

/-- A fork adds exactly one part for the new root and one per slot, in route order. -/
theorem forkAt_ids {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out) :
    out.map (·.asset.id) = parts.map (·.asset.id) ++ fresh :: route.map Prod.snd := by
  obtain ⟨_,built,rfl,_⟩ := parts.fork_result edit test root fresh route specs ok
  rw [List.map_append,parts.copy_ids edit root fresh route built]

/-- Every previously resolved placement still yields the identical asset. -/
theorem forkAt_preserves {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out)
    {i : I} {path : List S} {a : Asset I D} (hit : parts.resolve i path = some a) :
    out.resolve i path = some a := by
  obtain ⟨branch,_,rfl,_,valid⟩ := parts.fork_result edit test root fresh route specs ok
  cases h : parts.findPart i with
  | some p => exact (parts.resolve_append_parts valid branch h path).trans hit
  | none =>
    cases path with
    | nil => simp [resolve,h] at hit
    | cons => simp [follow,child,h] at hit

/-- A successful fork leaves every original part intact. Keeping the source
IDs in order restores the entire original catalog without comparing payloads. -/
theorem forkAt_undo {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out)
    (original : List (MountSpec I S R)) (passes : parts.audit test original = []) :
    out.applyPatch test (parts.map fun p => .keep p.asset.id) original = .ok parts := by
  obtain ⟨branch,_,rfl,checked,_⟩ := parts.fork_result edit test root fresh route specs ok
  have valid := ((audit_iff _ _ _).mp checked).1
  refine (applied_iff _ _ _ _ _).mpr ⟨valid,?_,passes⟩
  have restore (xs : Assembly I S D) (inside : xs ⊆ parts ++ branch) :
      (xs.map fun p => PartEdit.keep p.asset.id).mapM (Assembly.expandPart (parts ++ branch)) =
        .ok xs := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      have hit := findMember _ (ids_nodup _ valid) p (inside (List.mem_cons_self ..))
      have step : Assembly.expandPart (parts ++ branch) (.keep p.asset.id) = .ok p := by
        simp [expandPart,expandWith,hit]
      rw [List.map_cons,List.mapM_cons,step,ih (fun _ h => inside (List.mem_cons_of_mem _ h))]
      rfl
  exact restore parts (by intro x h; simp [h])

/-- Undo the fork on its immediate result using only the saved source IDs. -/
theorem AuditPlan.forkAt_undo [Hashable I] [Hashable S] {preview : AuditPlan I S D}
    (ok : parts.prepareAudit.forkAt test root fresh route edit specs = .ok preview)
    (original : List (MountSpec I S R)) (passes : parts.prepareAudit.audit test original = []) :
    preview.previewPatch test (parts.prepareAudit.ids.map PartEdit.keep) original =
      .ok parts.prepareAudit := by
  rw [prepareAudit_forkAt] at ok
  rw [prepareAudit_audit] at passes
  cases h : parts.forkAt test root fresh route edit specs with
  | error => simp [h,Except.map] at ok
  | ok updated =>
    simp only [h,Except.map,Except.ok.injEq] at ok
    subst preview
    rw [prepareAudit_previewPatch,
      show parts.prepareAudit.ids = parts.map (·.asset.id) from rfl,List.map_map]
    simp only [Function.comp_def,parts.forkAt_undo edit test root fresh route specs h original passes]
    rfl

end Assembly
end Gamelib
