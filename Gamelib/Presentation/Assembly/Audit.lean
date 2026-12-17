import Gamelib.Core.Foundation.Checks
import Gamelib.Presentation.Assembly.AuditPlan

/-! Validate mount specifications and revise content at a resolved path. -/

namespace Gamelib

/-- A resolved path with a globally consistent assembly and a checked payload. -/
structure Mounted {I S D : Type} [DecidableEq I] [DecidableEq S]
    (parts : Assembly I S D) (root : I) (path : List S) (rule : Check D) where
  asset : Asset I D
  valid : parts.issues = []
  resolved : parts.resolve root path = some asset
  accepted : rule.test asset.content = true

namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)

def mount (root : I) (path : List S) (rule : Check D) :
    Option (Mounted parts root path rule) :=
  if h : parts.issues = [] then
    match e : parts.resolve root path with
    | none => none
    | some a => if ok : rule.test a.content then some ⟨a,h,e,ok⟩ else none
  else none

theorem mount_iff (root : I) (path : List S) (rule : Check D) :
    (parts.mount root path rule).isSome ↔
      parts.issues = [] ∧ parts.needs root path rule.test := by
  unfold mount needs
  split
  · split <;> simp_all
  · simp_all

end Assembly

/-- Every rule applies to the same asset at this path. An optional allowlist
limits the occupied slots directly below it. -/
structure MountSpec (I S R : Type) where
  root : I
  path : List S
  rules : List R := []
  allowedSlots : Option (List S) := none
  deriving DecidableEq, Repr

inductive MountFailure (I S R : Type) where
  | missingPart (id : I)
  | missingSlot (parent : I) (slot : S)
  | rejected (id : I) (rule : R)
  | unexpected (parent : I) (slot : S) (child : I)
  deriving DecidableEq, Repr

inductive MountIssue (I S R : Type) where
  | invalid (problem : AssetIssue I S)
  | atPath (root : I) (path : List S) (failure : MountFailure I S R)
  deriving DecidableEq, Repr

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)
    (test : R → Asset I D → Bool)

private def mountResult (result : Except (PathFailure I S) (Unit × Part I S D)) :
    Except (MountFailure I S R) (Part I S D) :=
  match result with
  | .error (.missingPart i) => .error (.missingPart i)
  | .error (.missingSlot i slot) => .error (.missingSlot i slot)
  | .ok (_,part) => .ok part

private def locate (id : I) (path : List S) : Except (MountFailure I S R) (Part I S D) :=
  mountResult (parts.foldPath (fun _ _ => ()) () id path)

private theorem locate_eq (id : I) (path : List S) :
    (parts.locate (R := R) id path).toOption =
      (path.foldlM parts.child id).bind parts.findPart := by
  rw [← parts.foldPath_part (fun _ _ => ()) ()]
  unfold locate
  cases parts.foldPath (fun _ _ => ()) () id path with
  | error issue => cases issue <;> rfl
  | ok result => rfl

private def checkMountResult (spec : MountSpec I S R)
    (result : Except (MountFailure I S R) (Part I S D)) : List (MountFailure I S R) :=
  match result with
  | .error failure => [failure]
  | .ok p =>
    let rejected := (spec.rules.filter fun r => !test r p.asset).map (.rejected p.asset.id ·)
    match spec.allowedSlots with
    | none => rejected
    | some slots =>
      rejected ++ (p.children.filter fun m => !slots.contains m.slot).map
        (fun m => .unexpected p.asset.id m.slot m.child)

/-- Check one specification without validating the entire assembly. -/
def checkMount (spec : MountSpec I S R) : List (MountFailure I S R) :=
  checkMountResult test spec (parts.locate spec.root spec.path)

/-- Validate the assembly once. On a valid assembly, report all failed rules
and unexpected children in specification order. -/
def audit (specs : List (MountSpec I S R)) : List (MountIssue I S R) :=
  match parts.issues with
  | [] => specs.flatMap fun spec =>
    (parts.checkMount test spec).map (.atPath spec.root spec.path ·)
  | errors => errors.map .invalid

def AuditPlan.audit (plan : AuditPlan I S D) (accept : R → Asset I D → Bool)
    (specs : List (MountSpec I S R)) : List (MountIssue I S R) :=
  match plan.errors with
  | [] => specs.flatMap fun spec =>
    let result := plan.index.foldPath (fun _ _ => ()) () spec.root spec.path
    (checkMountResult accept spec (mountResult result)).map (.atPath spec.root spec.path ·)
  | errors => errors.map .invalid

@[simp] theorem prepareAudit_audit [Hashable I] [Hashable S] (specs : List (MountSpec I S R)) :
    parts.prepareAudit.audit test specs = parts.audit test specs := by
  unfold AuditPlan.audit
  rw [prepareAudit_errors]
  simp only [prepareAudit,index_foldPath,audit,checkMount,locate]

section Filter
variable (keep : I → List S → I → R → Bool)

/-- Retain rules by root, slot path, resolved asset ID and rule. The resulting
specifications are specific to this assembly's links. -/
def filterRules (specs : List (MountSpec I S R)) :=
  specs.map fun s =>
    match parts.resolve s.root s.path with
    | none => s
    | some a => {s with rules := s.rules.filter (keep s.root s.path a.id)}

theorem filterRules_mapContent (specs : List (MountSpec I S R)) (edit : I → D → D) :
    (parts.mapContent edit).filterRules keep specs = parts.filterRules keep specs := by
  unfold filterRules
  apply congrArg (fun f => specs.map f)
  funext s
  rw [resolve_mapContent]
  cases parts.resolve s.root s.path <;> rfl

private theorem locate_not_rejected (id : I) (path : List S) (i : I) (r : R) :
    parts.locate id path ≠ .error (.rejected i r) := by
  unfold locate mountResult
  split <;> simp

private theorem resolve_locate (root : I) (path : List S) :
    parts.resolve root path = (parts.locate (R := R) root path).toOption.map Part.asset := by
  rw [← parts.foldPath_resolve (fun _ _ => ()) ()]
  unfold locate
  cases parts.foldPath (fun _ _ => ()) () root path with
  | error issue => cases issue <;> rfl
  | ok result => rfl

/-- Filtering payload rules removes exactly their rejections from the audit.
Missing paths, structural issues and unexpected slots stay visible. -/
theorem audit_filterRules (specs : List (MountSpec I S R)) :
    parts.audit test (parts.filterRules keep specs) =
      (parts.audit test specs).filter fun issue => match issue with
        | .atPath root path (.rejected i r) => keep root path i r
        | _ => true := by
  unfold audit filterRules
  cases parts.issues with
  | cons e es =>
    have h : es.filter (fun _ => true) = es := List.filter_eq_self.mpr (by simp)
    simp [List.filter_map,Function.comp_def,h]
  | nil =>
    simp only [List.filter_flatMap,List.flatMap_map]
    apply congrArg (fun f => specs.flatMap f)
    funext s
    rw [parts.resolve_locate (R := R)]
    cases h : parts.locate (R := R) s.root s.path with
    | error e =>
      cases e with
      | rejected i r => exact False.elim (parts.locate_not_rejected _ _ i r h)
      | _ => simp [Except.toOption,checkMount,checkMountResult,h]
    | ok p =>
      cases hs : s.allowedSlots <;>
        simp [Except.toOption,checkMount,checkMountResult,h,hs,List.filter_map,Function.comp_def,
          List.filter_append,List.filter_filter,Bool.and_comm]

end Filter

private theorem checkMount_rejected (s : MountSpec I S R) (i : I) (r : R) :
    .rejected i r ∈ parts.checkMount test s ↔ r ∈ s.rules ∧
      ∃ a, parts.resolve s.root s.path = some a ∧ a.id = i ∧ ¬test r a := by
  rw [parts.resolve_locate (R := R)]
  unfold checkMount checkMountResult
  cases h : parts.locate (R := R) s.root s.path with
  | error e =>
    have ne : MountFailure.rejected i r ≠ e := by
      rintro rfl
      exact parts.locate_not_rejected _ _ i r h
    simp [Except.toOption,ne]
  | ok p =>
    cases s.allowedSlots <;> simp [Except.toOption] <;> grind

/-- A rejection identifies both the declared rule and the resolved asset
that failed it. Invalid assemblies report structural errors first. -/
theorem mem_rejected (specs : List (MountSpec I S R)) (root : I) (path : List S) (i : I) (r : R) :
    .atPath root path (.rejected i r) ∈ parts.audit test specs ↔
      parts.issues = [] ∧
      (∃ s ∈ specs, s.root = root ∧ s.path = path ∧ r ∈ s.rules) ∧
      ∃ a, parts.resolve root path = some a ∧ a.id = i ∧ ¬test r a := by
  unfold audit
  cases parts.issues with
  | cons => simp
  | nil =>
    simp only [List.mem_flatMap,List.mem_map,MountIssue.atPath.injEq,true_and]
    constructor
    · rintro ⟨s,ms,f,m,hr,hp,rfl⟩
      obtain ⟨mr,a,found,id,bad⟩ := (parts.checkMount_rejected test s i r).mp m
      exact ⟨⟨s,ms,hr,hp,mr⟩,a,by rwa [← hr,← hp],id,bad⟩
    · rintro ⟨⟨s,ms,rfl,rfl,mr⟩,hit⟩
      exact ⟨s,ms,_,(parts.checkMount_rejected test s i r).mpr ⟨mr,hit⟩,rfl,rfl,rfl⟩

def Meets (spec : MountSpec I S R) : Prop :=
  ∃ p, (spec.path.foldlM parts.child spec.root).bind parts.findPart = some p ∧
    (∀ r ∈ spec.rules, test r p.asset) ∧
    ∀ slots, spec.allowedSlots = some slots → ∀ m ∈ p.children, m.slot ∈ slots

theorem checkMount_iff (spec : MountSpec I S R) :
    parts.checkMount test spec = [] ↔ parts.Meets test spec := by
  unfold checkMount checkMountResult Meets
  rw [← locate_eq (R := R)]
  cases parts.locate (R := R) spec.root spec.path with
  | error => simp [Except.toOption]
  | ok p =>
    cases h : spec.allowedSlots <;>
      simp [Except.toOption,List.filter_eq_nil_iff]

theorem audit_iff (specs : List (MountSpec I S R)) :
    parts.audit test specs = [] ↔
      parts.issues = [] ∧ ∀ spec ∈ specs, parts.Meets test spec := by
  unfold audit
  cases parts.issues <;> simp [List.flatMap_eq_nil_iff,checkMount_iff]

/-- All checks on one path share a single resolved asset. -/
theorem audit_resolves {specs : List (MountSpec I S R)} {spec : MountSpec I S R}
    (ok : parts.audit test specs = []) (mem : spec ∈ specs) :
    ∃ a, parts.resolve spec.root spec.path = some a ∧ ∀ r ∈ spec.rules, test r a := by
  obtain ⟨p,found,all,_⟩ := ((parts.audit_iff test specs).mp ok).2 spec mem
  refine ⟨p.asset,?_,all⟩
  unfold resolve
  cases h : spec.path.foldlM parts.child spec.root with
  | none => simp [h] at found
  | some id =>
    simp [h] at found
    simp [found]

/-- Edit the asset shared by all paths to a given ID. -/
def editContent (id : I) (edit : D → D) : Assembly I S D :=
  parts.mapContent fun i d => if i = id then edit d else d

theorem resolve_editContent (id : I) (edit : D → D) (root : I) (path : List S) :
    (parts.editContent id edit).resolve root path = (parts.resolve root path).map fun asset =>
      if asset.id = id then {asset with content := edit asset.content} else asset := by
  rw [editContent,resolve_mapContent]
  cases parts.resolve root path with
  | none => rfl
  | some a => by_cases h : a.id = id <;> simp [h]

/-- Resolve the edit target once and return the revised assembly only when
its structure and all supplied mount requirements pass. -/
def reviseAt (root : I) (path : List S) (edit : D → D) (specs : List (MountSpec I S R)) :
    Except (List (MountIssue I S R)) (Assembly I S D) :=
  match parts.locate (R := R) root path with
  | .error failure =>
    match parts.issues with
    | [] => .error [.atPath root path failure]
    | errors => .error (errors.map .invalid)
  | .ok p =>
    let updated := parts.editContent p.asset.id edit
    match updated.audit test specs with
    | [] => .ok updated
    | issues => .error issues

theorem reviseAt_iff (root : I) (path : List S) (edit : D → D)
    (specs : List (MountSpec I S R)) (updated : Assembly I S D) :
    parts.reviseAt test root path edit specs = .ok updated ↔
      parts.issues = [] ∧
      (∃ asset, parts.resolve root path = some asset ∧ updated = parts.editContent asset.id edit) ∧
      ∀ s ∈ specs, updated.Meets test s := by
  rw [parts.resolve_locate (R := R)]
  unfold reviseAt
  cases parts.locate (R := R) root path with
  | error e => cases parts.issues <;> simp [Except.toOption]
  | ok p =>
    simp only [Except.toOption,Option.map_some,Option.some.injEq,exists_eq_left']
    have audited := (parts.editContent p.asset.id edit).audit_iff test specs
    have same : (parts.editContent p.asset.id edit).issues = parts.issues :=
      parts.issues_mapContent _
    rw [same] at audited
    cases eq : (parts.editContent p.asset.id edit).audit test specs with
    | nil =>
      obtain ⟨ok,all⟩ := audited.mp eq
      constructor
      · rintro h
        cases h
        exact ⟨ok,rfl,all⟩
      · rintro ⟨_,rfl,_⟩
        rfl
    | cons e es =>
      constructor
      · intro h; contradiction
      · rintro ⟨ok,rfl,all⟩
        have := audited.mpr ⟨ok,all⟩
        rw [eq] at this
        contradiction


/-- Report a matching path and asset ID or the failures at this path.
Call `issues` separately to check the whole assembly. -/
def inspectCandidate (rules : List R) (p : MountPath I S) :
    Option (MountPath I S × I) × List (MountIssue I S R) :=
  match parts.locate p.root p.path with
  | .error e => (none,[.atPath p.root p.path e])
  | .ok part =>
    let failed := rules.filter fun r => !test r part.asset
    (if failed.isEmpty then some (p,part.asset.id) else none,
      failed.map fun r => .atPath p.root p.path (.rejected part.asset.id r))

theorem inspectCandidate_hit (rules : List R) (p : MountPath I S) :
    (parts.inspectCandidate test rules p).1 = (do
      let a ← parts.resolve p.root p.path
      if rules.all (fun rule => test rule a) then some (p,a.id) else none) := by
  rw [parts.resolve_locate (R := R),inspectCandidate]
  cases parts.locate (R := R) p.root p.path <;>
    simp [Except.toOption,List.filter_eq_nil_iff]

theorem inspectCandidate_miss (rules : List R) (p : MountPath I S) :
    (parts.inspectCandidate test rules p).2 =
      (parts.checkMount test ⟨p.root,p.path,rules,none⟩).map (.atPath p.root p.path ·) := by
  unfold inspectCandidate checkMount checkMountResult
  cases parts.locate (R := R) p.root p.path <;> simp [Function.comp_def]


end Assembly
end Gamelib
