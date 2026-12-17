import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Assembly.Audit

/-! Count matching paths or assets and check the details of each matching mount. -/

namespace Gamelib

/-- Shared assets can fill several positions while contributing one catalog ID. -/
inductive MountUnit where
  | path | asset
  deriving DecidableEq, Repr

structure MountQuota (I S R : Type) where
  paths : List (MountPath I S)
  rules : List R
  count : Interval Nat
  unit : MountUnit := .path

inductive MountQuotaIssue (I S : Type) where
  | invalid (problem : AssetIssue I S)
  | count (index actual : Nat) (hits : List (MountPath I S × I))
  deriving DecidableEq, Repr

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)
    (test : R → Asset I D → Bool)

/-- Resolve each candidate path once. Missing paths and assets failing any
rule contribute no match. Use auditQuotas to check structural validity too. -/
def matchingMounts (q : MountQuota I S R) :=
  q.paths.eraseDups.filterMap fun p => do
    let a ← parts.resolve p.root p.path
    if q.rules.all (fun rule => test rule a) then some (p,a.id) else none

theorem matchingMounts_nodup (q : MountQuota I S R) :
    ((parts.matchingMounts test q).map Prod.fst).Nodup := by
  rw [matchingMounts,List.map_filterMap]
  apply List.Pairwise.filterMap _ _ (eraseDups_nodup _)
  intro a b ne x hx y hy
  simp only [Option.map_eq_some_iff,Option.bind_eq_bind,Option.bind_eq_some_iff] at hx hy
  obtain ⟨_,⟨_,_,ha⟩,rfl⟩ := hx
  obtain ⟨_,⟨_,_,hb⟩,rfl⟩ := hy
  split at ha <;> try contradiction
  split at hb <;> try contradiction
  cases ha
  cases hb
  exact ne

theorem mem_matchingMounts (q : MountQuota I S R) (p : MountPath I S) (id : I) :
    (p,id) ∈ parts.matchingMounts test q ↔ p ∈ q.paths ∧
      ∃ a, parts.resolve p.root p.path = some a ∧ a.id = id ∧
        ∀ rule ∈ q.rules, test rule a := by
  simp only [matchingMounts,List.mem_filterMap,List.mem_eraseDups,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨path,mem,a,res,h⟩
    split at h
    · rename_i pass
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨mem,a,res,rfl,List.all_eq_true.mp pass⟩
    · contradiction
  · rintro ⟨mem,a,res,rfl,pass⟩
    exact ⟨p,mem,a,res,by rw [ite_eq_left (List.all_eq_true.mpr pass)]⟩

omit [DecidableEq I] [DecidableEq S] in
private def countBy {K : Type} [DecidableEq K] (key : I → K) (unit : MountUnit)
    (hits : List (MountPath I S × I)) :=
  match unit with
  | .path => hits.length
  | .asset => (hits.map (key ∘ Prod.snd)).eraseDups.length

section ByKey
variable {K : Type} [DecidableEq K] (key : I → K)

/-- The key affects distinct-asset counts only. Path counts retain each occurrence. -/
def mountCountBy (q : MountQuota I S R) :=
  countBy key q.unit (parts.matchingMounts test q)

theorem mountCountBy_eq (q : MountQuota I S R) :
    parts.mountCountBy test key q =
      let hits := parts.matchingMounts test q
      match q.unit with
      | .path => hits.length
      | .asset => (hits.map (key ∘ Prod.snd)).eraseDups.length := rfl

/-- Counts are inclusive. Report every failed quota with its zero-based index
and matching paths. Structural issues take precedence over counting. -/
def auditQuotasBy (quotas : List (MountQuota I S R)) : List (MountQuotaIssue I S) :=
  match parts.issues with
  | [] => quotas.zipIdx.filterMap fun (q,i) =>
    let hits := parts.matchingMounts test q
    let n := countBy key q.unit hits
    if q.count.contains n then none else some (.count i n hits)
  | errors => errors.map .invalid

theorem auditQuotasBy_iff (quotas : List (MountQuota I S R)) :
    parts.auditQuotasBy test key quotas = [] ↔ parts.issues = [] ∧
      ∀ q ∈ quotas, q.count.contains (parts.mountCountBy test key q) := by
  unfold auditQuotasBy
  cases parts.issues with
  | cons => simp
  | nil =>
    rw [List.filterMap_eq_nil_iff]
    conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 quotas]
    simp [-List.zipIdx_map_fst,mountCountBy]

end ByKey

/-- Count each matching path or each distinct asset ID, according to the quota. -/
def mountCount (q : MountQuota I S R) := parts.mountCountBy test id q

/-- Check quotas using asset IDs as the distinct keys. -/
def auditQuotas (quotas : List (MountQuota I S R)) : List (MountQuotaIssue I S) :=
  parts.auditQuotasBy test id quotas

theorem auditQuotas_iff (quotas : List (MountQuota I S R)) :
    parts.auditQuotas test quotas = [] ↔ parts.issues = [] ∧
      ∀ q ∈ quotas, q.count.contains (parts.mountCount test q) := by
  exact parts.auditQuotasBy_iff test id quotas

theorem mountCount_pos (q : MountQuota I S R) :
    0 < parts.mountCount test q ↔ ∃ p ∈ q.paths, ∃ a,
      parts.resolve p.root p.path = some a ∧ ∀ rule ∈ q.rules, test rule a := by
  have pos : 0 < parts.mountCount test q ↔ ∃ hit, hit ∈ parts.matchingMounts test q := by
    unfold mountCount mountCountBy countBy
    have nonempty {X : Type} (xs : List X) : 0 < xs.length ↔ ∃ x, x ∈ xs :=
      List.length_pos_iff.trans ⟨List.exists_mem_of_ne_nil _,fun ⟨_,h⟩ => List.ne_nil_of_mem h⟩
    cases q.unit <;> simp only [nonempty,List.mem_eraseDups]
    simp [List.mem_map]
    exact exists_comm
  rw [pos]
  constructor
  · rintro ⟨⟨p,id⟩,hit⟩
    obtain ⟨mem,a,res,_,pass⟩ := (parts.mem_matchingMounts test q p id).mp hit
    exact ⟨p,mem,a,res,pass⟩
  · rintro ⟨p,mem,a,res,pass⟩
    exact ⟨(p,a.id),(parts.mem_matchingMounts test q p a.id).mpr ⟨mem,a,res,rfl,pass⟩⟩

end Assembly

/-- A path relative to a matched mount. An empty path checks the match itself. -/
structure MountDetail (S R : Type) where
  path : List S
  rules : List R := []
  allowedSlots : Option (List S) := none
  deriving DecidableEq, Repr

def MountDetail.atPath {I S R : Type} (d : MountDetail S R) (p : MountPath I S) :
    MountSpec I S R :=
  ⟨p.root,p.path ++ d.path,d.rules,d.allowedSlots⟩

/-- Select mounts by the quota rules, then check every matching occurrence. -/
structure MountGroup (I S R : Type) where
  quota : MountQuota I S R
  each : List (MountDetail S R)

inductive MountGroupIssue (I S R : Type) where
  | invalid (problem : AssetIssue I S)
  | count (index actual : Nat) (hits : List (MountPath I S × I))
  | detail (index : Nat) (anchor : MountPath I S) (id : I) (relative : List S)
      (failure : MountFailure I S R)
  deriving DecidableEq, Repr

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)
    (test : R → Asset I D → Bool)

section ByKey
variable {K : Type} [DecidableEq K] (key : I → K)

private def checkGroup (g : MountGroup I S R) (index : Nat) : List (MountGroupIssue I S R) :=
  let hits := parts.matchingMounts test g.quota
  let n := countBy key g.quota.unit hits
  let counts := if g.quota.count.contains n then [] else [MountGroupIssue.count index n hits]
  counts ++ hits.flatMap fun (anchor,id) =>
    g.each.flatMap fun d =>
      (parts.checkMount test ⟨id,d.path,d.rules,d.allowedSlots⟩).map (.detail index anchor id d.path ·)

/-- Check the structure once. On a valid assembly, report count errors before
detail errors in each group, including when the count exceeds the limit. -/
def auditGroupsBy (groups : List (MountGroup I S R)) : List (MountGroupIssue I S R) :=
  match parts.issues with
  | [] => groups.zipIdx.flatMap fun (g,i) => parts.checkGroup test key g i
  | errors => errors.map .invalid

def MeetsGroupBy (g : MountGroup I S R) : Prop :=
  g.quota.count.contains (parts.mountCountBy test key g.quota) ∧
    ∀ p ∈ g.quota.paths, ∀ a, parts.resolve p.root p.path = some a →
      (∀ rule ∈ g.quota.rules, test rule a) →
        ∀ d ∈ g.each, parts.Meets test (d.atPath p)

private theorem detail_iff {p : MountPath I S} {a : Asset I D}
    (found : parts.resolve p.root p.path = some a) (d : MountDetail S R) :
    parts.Meets test ⟨a.id,d.path,d.rules,d.allowedSlots⟩ ↔ parts.Meets test (d.atPath p) := by
  simp only [Meets,MountDetail.atPath,List.foldlM_append,parts.resolved_id found]
  rfl

private theorem checkGroup_iff (g : MountGroup I S R) (i : Nat) :
    parts.checkGroup test key g i = [] ↔ parts.MeetsGroupBy test key g := by
  simp only [checkGroup,MeetsGroupBy,mountCountBy,List.append_eq_nil_iff,List.flatMap_eq_nil_iff,
    List.map_eq_nil_iff,checkMount_iff,Prod.forall]
  refine and_congr ?_ ?_
  · split <;> simp_all
  · constructor
    · intro ok p m a found pass d md
      have hit := (parts.mem_matchingMounts test g.quota p a.id).mpr ⟨m,a,found,rfl,pass⟩
      exact (parts.detail_iff test found d).mp (ok p a.id hit d md)
    · intro ok p id hit d md
      obtain ⟨m,a,found,rfl,pass⟩ := (parts.mem_matchingMounts test g.quota p id).mp hit
      exact (parts.detail_iff test found d).mpr (ok p m a found pass d md)

theorem auditGroupsBy_iff (groups : List (MountGroup I S R)) :
    parts.auditGroupsBy test key groups = [] ↔
      parts.issues = [] ∧ ∀ g ∈ groups, parts.MeetsGroupBy test key g := by
  unfold auditGroupsBy
  cases parts.issues with
  | cons => simp
  | nil =>
    conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 groups]
    simp [-List.zipIdx_map_fst,List.flatMap_eq_nil_iff,checkGroup_iff]

end ByKey

/-- Count distinct assets by assembly ID and check every matching path. -/
def auditGroups (groups : List (MountGroup I S R)) :=
  parts.auditGroupsBy test id groups

def MeetsGroup (g : MountGroup I S R) := parts.MeetsGroupBy test id g

theorem auditGroups_iff (groups : List (MountGroup I S R)) :
    parts.auditGroups test groups = [] ↔
      parts.issues = [] ∧ ∀ g ∈ groups, parts.MeetsGroup test g :=
  parts.auditGroupsBy_iff test id groups

/-- Every detail resolves under the same matched asset, including shared instances. -/
theorem auditGroupsBy_resolves {K : Type} [DecidableEq K] (key : I → K)
    {groups : List (MountGroup I S R)} {g : MountGroup I S R}
    {p : MountPath I S} {id : I} {d : MountDetail S R}
    (ok : parts.auditGroupsBy test key groups = []) (member : g ∈ groups)
    (hit : (p,id) ∈ parts.matchingMounts test g.quota) (detail : d ∈ g.each) :
    ∃ a, parts.resolve id d.path = some a ∧ ∀ rule ∈ d.rules, test rule a := by
  obtain ⟨valid,all⟩ := (parts.auditGroupsBy_iff test key groups).mp ok
  obtain ⟨m,a,found,rfl,pass⟩ := (parts.mem_matchingMounts test g.quota p id).mp hit
  have checked := (all g member).2 p m a found pass d detail
  have clean := (parts.audit_iff test [d.atPath p]).mpr ⟨valid,by simpa using checked⟩
  rw [← parts.resolve_append found]
  exact parts.audit_resolves test clean (spec := d.atPath p) (by simp)

theorem auditGroups_resolves {groups : List (MountGroup I S R)} {g : MountGroup I S R}
    {p : MountPath I S} {id : I} {d : MountDetail S R}
    (ok : parts.auditGroups test groups = []) (member : g ∈ groups)
    (hit : (p,id) ∈ parts.matchingMounts test g.quota) (detail : d ∈ g.each) :
    ∃ a, parts.resolve id d.path = some a ∧ ∀ rule ∈ d.rules, test rule a :=
  parts.auditGroupsBy_resolves test _root_.id ok member hit detail

end Assembly

structure MountQuotaReport (I S R : Type) where
  actual : Nat
  shortage : Nat
  excess : Nat
  hits : List (MountPath I S × I)
  misses : List (MountIssue I S R)
  deriving Repr, DecidableEq

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)
    (test : R → Asset I D → Bool)

section ByKey
variable {K : Type} [DecidableEq K] (key : I → K)

/-- Inspect each distinct candidate once. Misses explain why a candidate
did not count, even when enough other candidates meet the quota. -/
def explainQuotaBy (q : MountQuota I S R) :
    Except (List (AssetIssue I S)) (MountQuotaReport I S R) :=
  match parts.issues with
  | [] =>
    let rows := q.paths.eraseDups.map (parts.inspectCandidate test q.rules)
    let hits := rows.filterMap Prod.fst
    let n := countBy key q.unit hits
    .ok ⟨n,q.count.first-n,n-q.count.last,hits,rows.flatMap Prod.snd⟩
  | errors => .error errors

theorem explainQuotaBy_error_iff (q : MountQuota I S R) (errors : List (AssetIssue I S)) :
    parts.explainQuotaBy test key q = .error errors ↔ parts.issues = errors ∧ errors ≠ [] := by
  unfold explainQuotaBy
  cases parts.issues <;> simp <;> grind

theorem explainQuotaBy_spec {q : MountQuota I S R} {report : MountQuotaReport I S R}
    (hit : parts.explainQuotaBy test key q = .ok report) :
    parts.issues = [] ∧ report.hits = parts.matchingMounts test q ∧
    report.actual = parts.mountCountBy test key q ∧
    report.shortage = q.count.first - report.actual ∧
    report.excess = report.actual - q.count.last ∧
    report.misses = parts.audit test
      (q.paths.eraseDups.map fun p => ⟨p.root,p.path,q.rules,none⟩) := by
  unfold explainQuotaBy at hit
  cases valid : parts.issues with
  | cons => simp [valid] at hit
  | nil =>
    simp only [valid] at hit
    cases hit
    simp [matchingMounts,mountCountBy,audit,valid,List.filterMap_map,List.flatMap_map,
      Function.comp_def,inspectCandidate_hit,inspectCandidate_miss]

theorem explainQuotaBy_ok_iff {q : MountQuota I S R} {report : MountQuotaReport I S R}
    (hit : parts.explainQuotaBy test key q = .ok report) :
    report.shortage = 0 ∧ report.excess = 0 ↔ parts.auditQuotasBy test key [q] = [] := by
  obtain ⟨valid,_,actual,shortage,excess,_⟩ := parts.explainQuotaBy_spec test key hit
  simp [auditQuotasBy_iff,valid,shortage,excess,actual,Interval.contains]
  omega

end ByKey

/-- Explain a quota using asset IDs as the distinct keys. -/
def explainQuota (q : MountQuota I S R) :
    Except (List (AssetIssue I S)) (MountQuotaReport I S R) :=
  parts.explainQuotaBy test id q

theorem explainQuota_error_iff (q : MountQuota I S R) (errors : List (AssetIssue I S)) :
    parts.explainQuota test q = .error errors ↔ parts.issues = errors ∧ errors ≠ [] := by
  exact parts.explainQuotaBy_error_iff test id q errors

theorem explainQuota_spec {q : MountQuota I S R} {report : MountQuotaReport I S R}
    (hit : parts.explainQuota test q = .ok report) :
    parts.issues = [] ∧ report.hits = parts.matchingMounts test q ∧
    report.actual = parts.mountCount test q ∧
    report.shortage = q.count.first - report.actual ∧
    report.excess = report.actual - q.count.last ∧
    report.misses = parts.audit test
      (q.paths.eraseDups.map fun p => ⟨p.root,p.path,q.rules,none⟩) := by
  exact parts.explainQuotaBy_spec test id hit

theorem explainQuota_ok_iff {q : MountQuota I S R} {report : MountQuotaReport I S R}
    (hit : parts.explainQuota test q = .ok report) :
    report.shortage = 0 ∧ report.excess = 0 ↔ parts.auditQuotas test [q] = [] := by
  exact parts.explainQuotaBy_ok_iff test id hit

end Assembly
end Gamelib
