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
