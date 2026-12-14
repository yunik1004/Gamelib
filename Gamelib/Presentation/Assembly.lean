import Gamelib.Presentation.Representation
namespace Gamelib

structure Mount (Slot Id : Type) where
  slot : Slot
  child : Id
  deriving Repr

structure Part (Id Slot Data : Type) where
  asset : Asset Id Data
  children : List (Mount Slot Id) := []
  deriving Repr

abbrev Assembly (Id Slot Data : Type) := List (Part Id Slot Data)

inductive AssetIssue (Id Slot : Type) where
  | duplicate (id : Id)
  | occupied (parent : Id) (slot : Slot)
  | missing (parent : Id) (slot : Slot) (child : Id)
  | cycle (path : List Id)
  deriving Repr, DecidableEq

namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (a : Assembly I S D)

def findPart (id : I) := a.find? fun p => p.asset.id == id

def child (id : I) (slot : S) : Option I := do
  let p ← a.findPart id
  let m ← p.children.find? fun m => m.slot == slot
  return m.child

def resolve (root : I) (path : List S) : Option (Asset I D) := do
  let id ← path.foldlM a.child root
  let part ← a.findPart id
  return part.asset

def needs (root : I) (path : List S) (test : D → Bool) : Bool :=
  (a.resolve root path).any fun asset => test asset.content

/-- Visit shared subassemblies once. Only ancestors of the current node form a cycle. -/
private def visit (path : List I) (id : I) : Nat → List I → Except (List I) (List I)
  | 0, _ => .error (path.reverse ++ [id])
  | fuel+1, seen => do
    if seen.contains id then return seen
    if path.contains id then
      let cycle := path.takeWhile (· != id)
      throw (id :: cycle.reverse ++ [id])
    let some p := a.findPart id | return seen
    let done ← p.children.foldlM (fun acc m => visit (id::path) m.child fuel acc) seen
    return id :: done

def issues : List (AssetIssue I S) :=
  let ids := a.map (·.asset.id)
  let duplicates := (ids.eraseDups.filter (fun i => ids.count i > 1)).map AssetIssue.duplicate
  let links := a.flatMap fun p =>
    let slots := p.children.map Mount.slot
    let used := (slots.eraseDups.filter fun s => slots.count s > 1).map
      (AssetIssue.occupied p.asset.id)
    used ++ p.children.filterMap fun m =>
      if ids.contains m.child then none else some (.missing p.asset.id m.slot m.child)
  match ids.foldlM (fun seen i => a.visit [] i (ids.length+1) seen) [] with
  | .ok _ => duplicates ++ links
  | .error path => duplicates ++ links ++ [.cycle path]

end Assembly
end Gamelib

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

private def locate (id : I) : List S → Except (MountFailure I S R) (Part I S D)
  | [] =>
    match parts.findPart id with
    | none => .error (.missingPart id)
    | some p => .ok p
  | slot :: path =>
    match parts.child id slot with
    | some next => locate next path
    | none =>
      if (parts.findPart id).isSome then .error (.missingSlot id slot)
      else .error (.missingPart id)

private theorem locate_eq (id : I) (path : List S) :
    (parts.locate (R := R) id path).toOption =
      (path.foldlM parts.child id).bind parts.findPart := by
  induction path generalizing id with
  | nil => simp [locate]; cases parts.findPart id <;> rfl
  | cons slot path ih =>
    rw [locate,List.foldlM_cons]
    cases parts.child id slot with
    | none => simp; split <;> rfl
    | some next => exact ih next

private def checkMount (spec : MountSpec I S R) : List (MountFailure I S R) :=
  match parts.locate spec.root spec.path with
  | .error failure => [failure]
  | .ok p =>
    let rejected := (spec.rules.filter fun r => !test r p.asset).map (.rejected p.asset.id ·)
    match spec.allowedSlots with
    | none => rejected
    | some slots =>
      rejected ++ (p.children.filter fun m => !slots.contains m.slot).map
        (fun m => .unexpected p.asset.id m.slot m.child)

/-- Validate the assembly once. On a valid assembly, report all failed rules
and unexpected children in specification order. -/
def audit (specs : List (MountSpec I S R)) : List (MountIssue I S R) :=
  match parts.issues with
  | [] => specs.flatMap fun spec =>
    (parts.checkMount test spec).map (.atPath spec.root spec.path ·)
  | errors => errors.map .invalid

def Meets (spec : MountSpec I S R) : Prop :=
  ∃ p, (spec.path.foldlM parts.child spec.root).bind parts.findPart = some p ∧
    (∀ r ∈ spec.rules, test r p.asset) ∧
    ∀ slots, spec.allowedSlots = some slots → ∀ m ∈ p.children, m.slot ∈ slots

private theorem checkMount_iff (spec : MountSpec I S R) :
    parts.checkMount test spec = [] ↔ parts.Meets test spec := by
  unfold checkMount Meets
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

end Assembly

structure MountPath (I S : Type) where
  root : I
  path : List S
  deriving DecidableEq, Repr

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

private def countMounts (unit : MountUnit) (hits : List (MountPath I S × I)) :=
  match unit with
  | .path => hits.length
  | .asset => (hits.map Prod.snd).eraseDups.length

def mountCount (q : MountQuota I S R) :=
  countMounts q.unit (parts.matchingMounts test q)

/-- Counts are inclusive. Report every failed quota with its zero-based index
and matching paths. Structural issues take precedence over counting. -/
def auditQuotas (quotas : List (MountQuota I S R)) : List (MountQuotaIssue I S) :=
  match parts.issues with
  | [] => quotas.zipIdx.filterMap fun (q,i) =>
    let hits := parts.matchingMounts test q
    let n := countMounts q.unit hits
    if q.count.contains n then none else some (.count i n hits)
  | errors => errors.map .invalid

theorem auditQuotas_iff (quotas : List (MountQuota I S R)) :
    parts.auditQuotas test quotas = [] ↔ parts.issues = [] ∧
      ∀ q ∈ quotas, q.count.contains (parts.mountCount test q) := by
  unfold auditQuotas
  cases parts.issues with
  | cons => simp
  | nil =>
    rw [List.filterMap_eq_nil_iff]
    conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 quotas]
    simp [-List.zipIdx_map_fst,mountCount]

theorem mountCount_pos (q : MountQuota I S R) :
    0 < parts.mountCount test q ↔ ∃ p ∈ q.paths, ∃ a,
      parts.resolve p.root p.path = some a ∧ ∀ rule ∈ q.rules, test rule a := by
  have pos : 0 < parts.mountCount test q ↔ ∃ hit, hit ∈ parts.matchingMounts test q := by
    unfold mountCount countMounts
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

private def inspectCandidate (rules : List R) (p : MountPath I S) :
    Option (MountPath I S × I) × List (MountIssue I S R) :=
  match parts.locate p.root p.path with
  | .error e => (none,[.atPath p.root p.path e])
  | .ok part =>
    let failed := rules.filter fun r => !test r part.asset
    (if failed.isEmpty then some (p,part.asset.id) else none,
      failed.map fun r => .atPath p.root p.path (.rejected part.asset.id r))

/-- Inspect each distinct candidate once. Misses explain why a candidate
did not count, even when enough other candidates meet the quota. -/
def explainQuota (q : MountQuota I S R) :
    Except (List (AssetIssue I S)) (MountQuotaReport I S R) :=
  match parts.issues with
  | [] =>
    let rows := q.paths.eraseDups.map (parts.inspectCandidate test q.rules)
    let hits := rows.filterMap Prod.fst
    let n := countMounts q.unit hits
    .ok ⟨n,q.count.first-n,n-q.count.last,hits,rows.flatMap Prod.snd⟩
  | errors => .error errors

private theorem candidate_hit (rules : List R) (p : MountPath I S) :
    (parts.inspectCandidate test rules p).1 = (do
      let a ← parts.resolve p.root p.path
      if rules.all (fun rule => test rule a) then some (p,a.id) else none) := by
  have eq : parts.resolve p.root p.path =
      (parts.locate (R := R) p.root p.path).toOption.map Part.asset := by
    rw [locate_eq]
    unfold resolve
    cases p.path.foldlM parts.child p.root with
    | none => rfl
    | some id => simp; cases parts.findPart id <;> rfl
  rw [eq,inspectCandidate]
  cases parts.locate (R := R) p.root p.path <;>
    simp [Except.toOption,List.filter_eq_nil_iff]

private theorem candidate_miss (rules : List R) (p : MountPath I S) :
    (parts.inspectCandidate test rules p).2 =
      (parts.checkMount test ⟨p.root,p.path,rules,none⟩).map (.atPath p.root p.path ·) := by
  unfold inspectCandidate checkMount
  cases parts.locate (R := R) p.root p.path <;> simp [Function.comp_def]

theorem explainQuota_error_iff (q : MountQuota I S R) (errors : List (AssetIssue I S)) :
    parts.explainQuota test q = .error errors ↔ parts.issues = errors ∧ errors ≠ [] := by
  unfold explainQuota
  cases parts.issues <;> simp <;> grind

theorem explainQuota_spec {q : MountQuota I S R} {report : MountQuotaReport I S R}
    (hit : parts.explainQuota test q = .ok report) :
    parts.issues = [] ∧ report.hits = parts.matchingMounts test q ∧
    report.actual = parts.mountCount test q ∧
    report.shortage = q.count.first - report.actual ∧
    report.excess = report.actual - q.count.last ∧
    report.misses = parts.audit test
      (q.paths.eraseDups.map fun p => ⟨p.root,p.path,q.rules,none⟩) := by
  unfold explainQuota at hit
  cases valid : parts.issues with
  | cons => simp [valid] at hit
  | nil =>
    simp only [valid] at hit
    cases hit
    simp [matchingMounts,mountCount,audit,valid,List.filterMap_map,List.flatMap_map,
      Function.comp_def,candidate_hit,candidate_miss]

theorem explainQuota_ok_iff {q : MountQuota I S R} {report : MountQuotaReport I S R}
    (hit : parts.explainQuota test q = .ok report) :
    report.shortage = 0 ∧ report.excess = 0 ↔ parts.auditQuotas test [q] = [] := by
  obtain ⟨valid,_,actual,shortage,excess,_⟩ := parts.explainQuota_spec test hit
  simp [auditQuotas_iff,valid,shortage,excess,actual,Interval.contains]
  omega

end Assembly

structure MountPair (I S R : Type) where
  left : MountPath I S
  right : MountPath I S
  rules : List R
  deriving DecidableEq, Repr

/-- Generate one comparison per pair of positions, earlier path first.
Empty and singleton lists generate no comparisons. -/
def MountPair.allPairs {I S R : Type} (rules : List R) :
    List (MountPath I S) → List (MountPair I S R)
  | [] => []
  | p :: ps => ps.map (fun q => ⟨p,q,rules⟩) ++ allPairs rules ps

inductive MountPairIssue (I S R : Type) where
  | invalid (problem : AssetIssue I S)
  | missingLeft (left right : MountPath I S)
  | missingRight (left right : MountPath I S)
  | rejected (left right : MountPath I S) (leftId rightId : I) (rule : R)
  deriving DecidableEq, Repr

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)
    (test : R → Asset I D → Asset I D → Bool)

private def checkPair (pair : MountPair I S R) : List (MountPairIssue I S R) :=
  let l := pair.left
  let r := pair.right
  match parts.resolve l.root l.path, parts.resolve r.root r.path with
  | none, none => [.missingLeft l r, .missingRight l r]
  | none, some _ => [.missingLeft l r]
  | some _, none => [.missingRight l r]
  | some a, some b =>
    (pair.rules.filter fun rule => !test rule a b).map (.rejected l r a.id b.id ·)

/-- Compare mounted assets in the supplied direction. Both paths must resolve,
even when the pair has no rules. Structural errors take precedence. -/
def auditPairs (pairs : List (MountPair I S R)) : List (MountPairIssue I S R) :=
  match parts.issues with
  | [] => pairs.flatMap (parts.checkPair test)
  | errors => errors.map .invalid

def MeetsPair (pair : MountPair I S R) : Prop :=
  ∃ a b, parts.resolve pair.left.root pair.left.path = some a ∧
    parts.resolve pair.right.root pair.right.path = some b ∧
    ∀ r ∈ pair.rules, test r a b

private theorem checkPair_iff (pair : MountPair I S R) :
    parts.checkPair test pair = [] ↔ parts.MeetsPair test pair := by
  unfold checkPair MeetsPair
  dsimp only
  cases parts.resolve pair.left.root pair.left.path <;>
    cases parts.resolve pair.right.root pair.right.path <;>
      simp [List.filter_eq_nil_iff]

theorem auditPairs_iff (pairs : List (MountPair I S R)) :
    parts.auditPairs test pairs = [] ↔
      parts.issues = [] ∧ ∀ pair ∈ pairs, parts.MeetsPair test pair := by
  unfold auditPairs
  cases parts.issues <;> simp [List.flatMap_eq_nil_iff,checkPair_iff]

theorem auditPairs_allPairs_iff (rules : List R) (paths : List (MountPath I S)) :
    parts.auditPairs test (MountPair.allPairs rules paths) = [] ↔
      parts.issues = [] ∧ paths.Pairwise (fun p q => parts.MeetsPair test ⟨p,q,rules⟩) := by
  rw [auditPairs_iff]
  apply and_congr_right
  intro _
  induction paths with
  | nil => simp [MountPair.allPairs]
  | cons p ps ih =>
    simp only [MountPair.allPairs,List.forall_mem_append,List.forall_mem_map,
      List.pairwise_cons,ih]

end Assembly
end Gamelib

namespace Gamelib.Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)

private theorem fold_ok {A B E : Type} (f : B → A → Except E B) (xs : List A)
    (step : ∀ x ∈ xs, ∀ b, ∃ c, f b x = .ok c) (start : B) :
    ∃ result, xs.foldlM f start = .ok result := by
  induction xs generalizing start with
  | nil => exact ⟨start,rfl⟩
  | cons x xs ih =>
    obtain ⟨c,hit⟩ := step x (by simp) start
    rw [List.foldlM_cons,hit]
    exact ih (fun y m => step y (List.mem_cons_of_mem _ m)) c

omit [DecidableEq S] in
private theorem visit_rank (rank : I → Nat)
    (down : ∀ p ∈ parts, ∀ m ∈ p.children, rank m.child < rank p.asset.id)
    (fuel : Nat) (path : List I) (id : I) (seen : List I)
    (lt : rank id < fuel) (anc : ∀ x ∈ path, rank id < rank x) :
    ∃ result, parts.visit path id fuel seen = .ok result := by
  induction fuel generalizing path id seen with
  | zero => omega
  | succ fuel ih =>
    have fresh : id ∉ path := fun m => (Nat.lt_irrefl _) (anc id m)
    rw [visit]
    cases h : seen.contains id with
    | true => exact ⟨seen,rfl⟩
    | false =>
      have absent : path.contains id = false := by simp [fresh]
      rw [absent]
      cases hit : parts.findPart id with
      | none => exact ⟨seen,rfl⟩
      | some p =>
        have mem := List.mem_of_find?_eq_some hit
        have matched := List.find?_some hit
        have same : p.asset.id = id := beq_iff_eq.mp matched
        have step (m : Mount S I) (hm : m ∈ p.children) (b : List I) :
            ∃ c, parts.visit (id :: path) m.child fuel b = .ok c := by
          have below := down p mem m hm
          rw [same] at below
          apply ih _ _ _ (by omega)
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact below
          · exact Nat.lt_trans below (anc _ hx)
        obtain ⟨result,ok⟩ := fold_ok
          (fun b m => parts.visit (id :: path) m.child fuel b) p.children step seen
        refine ⟨id :: result,?_⟩
        simp [ok]
        rfl

/-- A decreasing rank rules out cycles. The rank bound ensures that the
structural check has enough fuel for every path. -/
theorem issues_eq_nil_of_rank (rank : I → Nat)
    (unique : (parts.map (·.asset.id)).Nodup)
    (slots : ∀ p ∈ parts, (p.children.map Mount.slot).Nodup)
    (present : ∀ p ∈ parts, ∀ m ∈ p.children, m.child ∈ parts.map (·.asset.id))
    (bounded : ∀ p ∈ parts, rank p.asset.id ≤ parts.length)
    (down : ∀ p ∈ parts, ∀ m ∈ p.children, rank m.child < rank p.asset.id) :
    parts.issues = [] := by
  let ids := parts.map (·.asset.id)
  have step (i : I) (hi : i ∈ ids) (seen : List I) :
      ∃ result, parts.visit [] i (ids.length+1) seen = .ok result := by
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hi
    exact parts.visit_rank rank down _ _ _ _ (by simpa [ids] using Nat.lt_succ_of_le (bounded p m)) (by simp)
  obtain ⟨result,ok⟩ := fold_ok (fun b i => parts.visit [] i (ids.length+1) b) ids step []
  unfold issues
  dsimp only
  rw [ok]
  simp only [List.append_eq_nil_iff,List.map_eq_nil_iff,List.filter_eq_nil_iff,
    List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff,List.mem_eraseDups]
  constructor
  · intro i mem
    simp [unique.count_of_mem mem]
  · intro p mem
    constructor
    · intro s hs
      simp [(slots p mem).count_of_mem hs]
    · intro m hm
      simp [present p mem m hm]

end Gamelib.Assembly
