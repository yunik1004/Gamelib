import Gamelib.Presentation.Assembly.Audit

/-! Edit shared payloads, compute content differences and undo accepted edits. -/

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

private def readEdit [Hashable I]
    (table : @Std.HashMap (Option I) (ContentEdit I S D) instBEqOfDecidableEq _) (i : I) :=
  table[some i]?

omit [DecidableEq D] [DecidableEq S] in
private theorem readEdit_eq [Hashable I] (rows : List (Option I × ContentEdit I S D)) :
    readEdit (Internal.firstTable Prod.fst Prod.snd rows) = firstEdit rows := by
  funext i
  simp only [readEdit,Internal.firstTable_eq,firstEdit]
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
    -- Capture the table itself so each lookup only probes it.
    let table := Internal.firstTable Prod.fst Prod.snd rows
    let lookup := readEdit table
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
  simp only [AuditPlan.reviseMany,errors,idx,index_resolve,readEdit_eq,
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
    have found := parts.findPart_of_mem (parts.ids_nodup clean) p hp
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
  have found := parts.findPart_of_mem (parts.ids_nodup clean) p hp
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
  have before := parts.findPart_of_mem (parts.ids_nodup clean) p hp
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

end Gamelib
