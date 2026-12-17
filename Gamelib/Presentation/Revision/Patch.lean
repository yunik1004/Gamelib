import Gamelib.Presentation.Assembly.Audit

/-! Apply structural patches, count payloads and detect stale source dependencies. -/

namespace Gamelib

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

/-- Recover any audited selection of unchanged parts in the requested order.
The source may include extra parts and use a different order. -/
theorem applyPatch_keep (target : Assembly I S D) (specs : List (MountSpec I S R))
    (valid : parts.issues = []) (inside : target ⊆ parts) (passes : target.audit test specs = []) :
    parts.applyPatch test (target.map fun p => .keep p.asset.id) specs = .ok target := by
  refine (applied_iff _ _ _ _ _).mpr ⟨valid,?_,passes⟩
  have restore (xs : Assembly I S D) (inside : xs ⊆ parts) :
      (xs.map fun p => PartEdit.keep p.asset.id).mapM (Assembly.expandPart parts) =
        .ok xs := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      have hit := findPart_of_mem _ (ids_nodup _ valid) p (inside (List.mem_cons_self ..))
      have step : Assembly.expandPart parts (.keep p.asset.id) = .ok p := by
        simp [expandPart,expandWith,hit]
      rw [List.map_cons,List.mapM_cons,step,ih (fun _ h => inside (List.mem_cons_of_mem _ h))]
      rfl
  exact restore target inside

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
end Gamelib
