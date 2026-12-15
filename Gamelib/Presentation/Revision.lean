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

private def update (rows : List (Option I × ContentEdit I S D)) (id : I) (old : D) :=
  ((firstEdit rows id).map ContentEdit.value).getD old

variable [DecidableEq D]

private def problem (rows : List (Option I × ContentEdit I S D))
    (row : Option I × ContentEdit I S D) : Option (RevisionIssue I S R) := do
  let some id := row.1 | return .unresolved row.2.target
  let some prior := firstEdit rows id | return .unresolved row.2.target
  if prior.value = row.2.value then none
  else return .conflict id prior.target row.2.target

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
    | none => simp [problem,hit] at h
    | some x =>
      refine ⟨x,rfl,?_⟩
      cases found : firstEdit (parts.targets edits) x.id with
      | none => simp [problem,hit,found] at h
      | some prior =>
        simp [problem,hit,found] at h
        simp [update,found,h]
  · intro id unused old
    have missing : firstEdit (parts.targets edits) id = none := by
      unfold firstEdit
      rw [List.find?_eq_none.mpr]
      · rfl
      intro row mem
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
      simpa using unused e he
    simp [update,missing]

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
  simp [problem,hx,first,same]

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

private def replacement? (id : I) : Option D := do
  let before ← parts.findPart id
  let after ← target.findPart id
  if before.asset.content = after.asset.content then none else some after.asset.content

/-- List changed payloads for IDs shared by both assemblies, in source order.
Direct ID paths avoid repeating a replacement for every alias. -/
def contentDiff : List (ContentEdit I S D) :=
  parts.filterMap fun p =>
    (parts.replacement? target p.asset.id).map fun value => ⟨⟨p.asset.id,[]⟩,value⟩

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
      simp [replacement?,h,g]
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
      | none => simp [replacement?,hp] at h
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
  simp [patch,replacement?,before,after]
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

private def expandPart : PartEdit I S D → Except I (Part I S D)
  | .put p => .ok p
  | .keep id =>
    match parts.findPart id with
    | none => .error id
    | some p => .ok p
  | .relink id children =>
    match parts.findPart id with
    | none => .error id
    | some p => .ok {p with children}

/-- Read references from the source, then validate the complete output.
Entries follow output order, so a child can precede or follow its parent. -/
def applyPatch (patch : List (PartEdit I S D)) (specs : List (MountSpec I S R)) :
    Except (PatchIssue I S R) (Assembly I S D) :=
  match parts.issues with
  | err :: rest => .error (.invalidSource (err :: rest))
  | [] =>
    match patch.mapM parts.expandPart with
    | .error id => .error (.missingSource id)
    | .ok result =>
      match Assembly.audit result test specs with
      | [] => .ok result
      | err :: rest => .error (.rejected (err :: rest))

private theorem applied_iff (patch : List (PartEdit I S D)) (specs : List (MountSpec I S R))
    (target : Assembly I S D) :
    parts.applyPatch test patch specs = .ok target ↔ parts.issues = [] ∧
      patch.mapM parts.expandPart = .ok target ∧ target.audit test specs = [] := by
  unfold applyPatch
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

private def encodePart (p : Part I S D) : PartEdit I S D :=
  match parts.findPart p.asset.id with
  | none => .put p
  | some old =>
    if old.asset ≠ p.asset then .put p
    else if old.children = p.children then .keep p.asset.id
    else .relink p.asset.id p.children

/-- Describe the complete target, including its order, mount links and asset intent. -/
def partDiff (target : Assembly I S D) := target.map parts.encodePart

private theorem expand_encode (p : Part I S D) :
    parts.expandPart (parts.encodePart p) = .ok p := by
  unfold encodePart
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
      simp [expandPart,h]
    · simp [expandPart,h,eq]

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

/-- Count complete part payloads, excluding references and link-only changes. -/
def payloadCount (patch : List (PartEdit I S D)) :=
  patch.countP fun entry => match entry with | .put _ => true | _ => false

private theorem encoded_le (entry : PartEdit I S D) (p : Part I S D)
    (ok : parts.expandPart entry = .ok p) :
    payloadCount [parts.encodePart p] ≤ payloadCount [entry] := by
  cases entry with
  | put q => simp [payloadCount,List.countP_cons]; grind
  | keep id =>
    unfold expandPart at ok
    cases h : parts.findPart id <;> simp [h] at ok
    subst p
    have same : _ := List.find?_some h
    simp at same
    simp [encodePart,same,h,payloadCount]
  | relink id children =>
    unfold expandPart at ok
    cases h : parts.findPart id <;> simp [h] at ok
    subst p
    have same : _ := List.find?_some h
    simp at same
    simp [encodePart,same,h,payloadCount]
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

/-- Report every entry whose output depends on a changed source value.
A relink replaces the old children and therefore only reads the asset. -/
def patchConflicts : List (PartEdit I S D) :=
  patch.filter fun entry =>
    (current.expandPart entry).toOption != (base.expandPart entry).toOption

/-- Compare the source dependencies before applying a patch. Changes to
omitted parts and overwritten fields are discarded by the patch. -/
def applyPatchFrom : Except (ReplayIssue I S D R) (Assembly I S D) :=
  match current.patchConflicts base patch with
  | e :: es => .error (.stale (e :: es))
  | [] =>
    match current.applyPatch test patch specs with
    | .error issue => .error (.failed issue)
    | .ok result => .ok result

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
        simp only [patchConflicts,List.filter_eq_nil_iff,List.forall_mem_cons,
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
  unfold applyPatchFrom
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
end Gamelib
