import Gamelib.Verification.Assignment.Basic
import Gamelib.Presentation.Representation
namespace Gamelib

structure Mount (Slot Id : Type) where
  slot : Slot
  child : Id
  deriving Repr, DecidableEq

structure Part (Id Slot Data : Type) where
  asset : Asset Id Data
  children : List (Mount Slot Id) := []
  deriving Repr, DecidableEq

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

private theorem resolved_id {root : I} {path : List S} {asset : Asset I D}
    (hit : a.resolve root path = some asset) :
    path.foldlM a.child root = some asset.id := by
  unfold resolve at hit
  cases h : path.foldlM a.child root with
  | none => simp [h] at hit
  | some id =>
    cases hp : a.findPart id with
    | none => simp [h,hp] at hit
    | some part =>
      have eq : part.asset.id = id := by simpa using List.find?_some hp
      simp [h,hp] at hit
      rw [← hit,eq]

/-- Continue from a resolved asset without walking its original path again. -/
theorem resolve_append {root : I} {path : List S} {asset : Asset I D}
    (hit : a.resolve root path = some asset) (tail : List S) :
    a.resolve root (path ++ tail) = a.resolve asset.id tail := by
  unfold resolve
  rw [List.foldlM_append,a.resolved_id hit]
  rfl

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

variable (edit : I → D → D)

/-- Update payloads by asset ID. Keep identifiers, intent, links and part order. -/
def mapContent : Assembly I S D :=
  a.map fun p => {p with asset := {p.asset with content := edit p.asset.id p.asset.content}}

omit [DecidableEq S] in
theorem findPart_mapContent (id : I) :
    (a.mapContent edit).findPart id = (a.findPart id).map fun p =>
      {p with asset := {p.asset with content := edit p.asset.id p.asset.content}} := by
  rw [mapContent,findPart,List.find?_map]
  rfl

theorem child_mapContent : (a.mapContent edit).child = a.child := by
  funext id slot
  unfold child
  rw [findPart_mapContent]
  cases a.findPart id <;> rfl

theorem resolve_mapContent (root : I) (path : List S) :
    (a.mapContent edit).resolve root path = (a.resolve root path).map fun x =>
      {x with content := edit x.id x.content} := by
  unfold resolve
  rw [child_mapContent]
  cases path.foldlM a.child root with
  | none => rfl
  | some i =>
    simp only [bind,Option.bind,findPart_mapContent]
    cases a.findPart i <;> rfl

omit [DecidableEq S] in
private theorem visit_mapContent (fuel : Nat) (path : List I) (id : I) (seen : List I) :
    (a.mapContent edit).visit path id fuel seen = a.visit path id fuel seen := by
  induction fuel generalizing path id seen with
  | zero => rfl
  | succ n ih =>
    rw [visit,visit,findPart_mapContent]
    have same : (fun acc (m : Mount S I) =>
        (a.mapContent edit).visit (id::path) m.child n acc) =
        (fun acc m => a.visit (id::path) m.child n acc) := by
      funext acc m
      exact ih _ _ _
    cases a.findPart id <;> simp [same]

theorem issues_mapContent : (a.mapContent edit).issues = a.issues := by
  unfold issues
  simp only [visit_mapContent]
  simp only [mapContent,List.map_map,Function.comp_def,List.flatMap_map]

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
  induction path generalizing id with
  | nil => unfold locate; split <;> simp
  | cons slot path ih =>
    rw [locate]
    split
    · exact ih _
    · split <;> simp

private theorem resolve_locate (root : I) (path : List S) :
    parts.resolve root path = (parts.locate (R := R) root path).toOption.map Part.asset := by
  rw [locate_eq]
  unfold resolve
  cases path.foldlM parts.child root with
  | none => rfl
  | some id => cases h : parts.findPart id <;> simp [h]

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
      | _ => simp [Except.toOption,checkMount,h]
    | ok p =>
      cases hs : s.allowedSlots <;>
        simp [Except.toOption,checkMount,h,hs,List.filter_map,Function.comp_def,
          List.filter_append,List.filter_filter,Bool.and_comm]

end Filter

private theorem checkMount_rejected (s : MountSpec I S R) (i : I) (r : R) :
    .rejected i r ∈ parts.checkMount test s ↔ r ∈ s.rules ∧
      ∃ a, parts.resolve s.root s.path = some a ∧ a.id = i ∧ ¬test r a := by
  rw [parts.resolve_locate (R := R)]
  unfold checkMount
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
  have found : parts.resolve root path =
      (parts.locate (R := R) root path).toOption.map Part.asset := by
    rw [locate_eq]
    unfold resolve
    cases path.foldlM parts.child root with
    | none => rfl
    | some i => simp only [bind,Option.bind]; cases parts.findPart i <;> rfl
  rw [found]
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

end Assembly

/-- Match a single variant across a list of named mount requirements. -/
inductive VariantMatch (I S V A : Type) where
  | invalid (issues : List (AssetIssue I S))
  | noVariants
  | matches (variants : List V)
  | conflict (requirements : List A)
  deriving Repr, DecidableEq

namespace Assembly
variable {I S D R V A : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (test : R → Asset I D → Bool)
  (variants : List V) (spec : V → A → MountSpec I S R)

private def candidates (items : List A) :=
  variants.filter fun v => items.all fun a => (parts.checkMount test (spec v a)).isEmpty

private theorem mem_candidates (items : List A) (v : V) :
    v ∈ parts.candidates test variants spec items ↔
      v ∈ variants ∧ ∀ a ∈ items, parts.Meets test (spec v a) := by
  simp [candidates,checkMount_iff]

/-- Keep all matching variants in input order. If none match, isolate a
conflicting subset of the requirements. Check the assembly structure once. -/
def matchVariants (items : List A) : VariantMatch I S V A :=
  let errors := parts.issues
  if !errors.isEmpty then .invalid errors
  else if variants.isEmpty then .noVariants
  else
    let viable := parts.candidates test variants spec
    let hits := viable items
    if hits.isEmpty then .conflict (Assignment.isolate (fun xs => !(viable xs).isEmpty) items)
    else .matches hits

theorem matchVariants_spec (items : List A) :
    let fits := fun v xs => v ∈ variants ∧ ∀ a ∈ xs, parts.Meets test (spec v a)
    match parts.matchVariants test variants spec items with
    | .invalid errors => errors = parts.issues ∧ errors ≠ []
    | .noVariants => parts.issues = [] ∧ variants = []
    | .matches hits => parts.issues = [] ∧ hits ≠ [] ∧ hits.Sublist variants ∧
        ∀ v, v ∈ hits ↔ fits v items
    | .conflict core => parts.issues = [] ∧ core.Sublist items ∧ core ≠ [] ∧
        (¬ ∃ v, fits v core) ∧
        ∀ ys, ys.Sublist core → ys.length < core.length → ∃ v, fits v ys := by
  let viable := parts.candidates test variants spec
  let P := fun xs : List A => ∃ v, v ∈ variants ∧ ∀ a ∈ xs, parts.Meets test (spec v a)
  have check (xs : List A) : (!(viable xs).isEmpty) = true ↔ P xs := by
    rw [Bool.not_eq_true',List.isEmpty_eq_false_iff]
    constructor
    · intro h
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨v,(parts.mem_candidates test variants spec xs v).mp hv⟩
    · rintro ⟨v,h⟩
      exact List.ne_nil_of_mem ((parts.mem_candidates test variants spec xs v).mpr h)
  unfold matchVariants
  dsimp only
  by_cases clean : parts.issues = []
  case neg =>
    simp [clean]
  rw [ite_eq_right (by simp [clean])]
  by_cases nonempty : variants = []
  · rw [ite_eq_left (by simp [nonempty])]
    exact ⟨clean,nonempty⟩
  rw [ite_eq_right (by simpa using nonempty)]
  by_cases empty : viable items = []
  · rw [ite_eq_left (List.isEmpty_iff.mpr empty)]
    have bad : ¬ P items := by rw [← check]; simp [empty]
    have minimal := Assignment.isolate_spec _ P check (by
      rintro xs ys sub ⟨v,h,all⟩
      exact ⟨v,h,fun a mem => all a (sub.subset mem)⟩) items bad
    obtain ⟨sub,fail,smaller⟩ := minimal
    refine ⟨clean,sub,?_,fail,smaller⟩
    intro nil
    apply fail
    unfold P
    rw [nil]
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨v,hv,by simp⟩
  · rw [ite_eq_right (fun h => empty (List.isEmpty_iff.mp h))]
    exact ⟨clean,empty,List.filter_sublist ..,parts.mem_candidates test variants spec items⟩

/-- One charge per unmet preference, even when several checks fail at its path. -/
structure VariantReport (I S R V A : Type) where
  variant : V
  misses : List (A × List (MountIssue I S R))
  cost : Nat
  deriving Repr, DecidableEq

variable (required preferred : List A) (price : V → A → Nat)

/-- Score one candidate on an already validated assembly. -/
def variantReport (v : V) : VariantReport I S R V A :=
  let misses := preferred.filterMap fun a =>
    let s := spec v a
    let failures := parts.checkMount test s
    if failures.isEmpty then none
    else some (a,failures.map (.atPath s.root s.path ·))
  ⟨v,misses,(misses.map fun row => price v row.1).sum⟩

private theorem variantReport_misses (v : V) :
    (parts.variantReport test spec preferred price v).misses.map Prod.fst =
      preferred.filter fun a => !(parts.checkMount test (spec v a)).isEmpty := by
  induction preferred with
  | nil => rfl
  | cons a as ih =>
    unfold variantReport at *
    simp only [List.filterMap_cons,List.filter_cons]
    by_cases h : parts.checkMount test (spec v a) = [] <;> simp [h] at ih ⊢ <;> exact ih

theorem variantReport_miss_iff (v : V) (a : A) :
    a ∈ (parts.variantReport test spec preferred price v).misses.map Prod.fst ↔
      a ∈ preferred ∧ ¬ parts.Meets test (spec v a) := by
  rw [variantReport_misses]
  simp [checkMount_iff]

theorem variantReport_issues (v : V) (clean : parts.issues = []) :
    (parts.variantReport test spec preferred price v).misses.flatMap Prod.snd =
      parts.audit test (preferred.map (spec v)) := by
  induction preferred with
  | nil => simp [variantReport,audit,clean]
  | cons a as ih =>
    by_cases h : parts.checkMount test (spec v a) = [] <;>
      simp [variantReport,audit,clean,h] at ih ⊢ <;> simp [ih]

theorem variantReport_cost (v : V) (clean : parts.issues = []) :
    (parts.variantReport test spec preferred price v).cost =
      ((preferred.filter fun a => !(parts.audit test [spec v a]).isEmpty).map (price v)).sum := by
  have same := parts.variantReport_misses test spec preferred price v
  have keys : (parts.variantReport test spec preferred price v).misses.map Prod.fst =
      preferred.filter fun a => !(parts.audit test [spec v a]).isEmpty := by
    rw [same]
    simp [audit,clean]
  rw [← keys,List.map_map]
  rfl

/-- Keep every least-cost variant satisfying the required mounts. Diagnose
conflicts using only the required mounts, before pricing any preferences. -/
def preferVariants : VariantMatch I S (VariantReport I S R V A) A :=
  match parts.matchVariants test variants spec required with
  | .invalid errors => .invalid errors
  | .noVariants => .noVariants
  | .conflict core => .conflict core
  | .matches hits =>
    let rows := hits.map (parts.variantReport test spec preferred price)
    let best := (rows.map VariantReport.cost).min?
    .matches (rows.filter fun row => some row.cost == best)

theorem preferVariants_spec :
    let report := parts.variantReport test spec preferred price
    let eligible := fun v => v ∈ variants ∧ ∀ a ∈ required, parts.Meets test (spec v a)
    match parts.preferVariants test variants spec required preferred price with
    | .invalid errors => parts.matchVariants test variants spec required = .invalid errors
    | .noVariants => parts.matchVariants test variants spec required = .noVariants
    | .conflict core => parts.matchVariants test variants spec required = .conflict core
    | .matches rows => parts.issues = [] ∧ rows ≠ [] ∧
        rows.Sublist (variants.map report) ∧
        ∀ row, row ∈ rows ↔ row = report row.variant ∧ eligible row.variant ∧
          ∀ v, eligible v → row.cost ≤ (report v).cost := by
  have h := parts.matchVariants_spec test variants spec required
  unfold preferVariants
  cases eq : parts.matchVariants test variants spec required with
  | invalid | noVariants | conflict => rfl
  | «matches» hits =>
    rw [eq] at h
    obtain ⟨clean,nonempty,sub,mem⟩ := h
    let report := parts.variantReport test spec preferred price
    let rows := hits.map report
    have someMin : (rows.map VariantReport.cost).min? ≠ none := by
      simp [rows,nonempty]
    obtain ⟨n,hn⟩ := Option.ne_none_iff_exists'.mp someMin
    obtain ⟨found,least⟩ := List.min?_eq_some_iff.mp hn
    obtain ⟨winner,win,cost⟩ := List.mem_map.mp found
    refine ⟨clean,?_,(List.filter_sublist ..).trans (sub.map report),?_⟩
    · apply List.ne_nil_of_mem (a := winner)
      exact List.mem_filter.mpr ⟨win,beq_iff_eq.mpr (by rw [cost]; exact hn.symm)⟩
    · intro row
      rw [List.mem_filter,beq_iff_eq]
      constructor
      · rintro ⟨inRows,best⟩
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inRows
        refine ⟨rfl,(mem x).mp hx,?_⟩
        intro y hy
        have same := Option.some.inj (best.trans hn)
        rw [same]
        exact least _ (List.mem_map.mpr ⟨report y,List.mem_map_of_mem ((mem y).mpr hy),rfl⟩)
      · rintro ⟨same,valid,low⟩
        have member : row ∈ rows := List.mem_map.mpr ⟨_,(mem _).mpr valid,same.symm⟩
        refine ⟨member,?_⟩
        obtain ⟨x,hx,hwin⟩ := List.mem_map.mp win
        have top := low x ((mem x).mp hx)
        change row.cost ≤ (report x).cost at top
        rw [hwin,cost] at top
        have equal := Nat.le_antisymm top (least _ (List.mem_map_of_mem member))
        rw [equal]
        exact hn.symm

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

private def countMounts (unit : MountUnit) (hits : List (MountPath I S × I)) :=
  countBy id unit hits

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
    unfold mountCount countMounts countBy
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

/-- The key affects distinct-asset counts only. Path counts retain each occurrence. -/
def mountCountBy (q : MountQuota I S R) :=
  countBy key q.unit (parts.matchingMounts test q)

theorem mountCountBy_eq (q : MountQuota I S R) :
    parts.mountCountBy test key q =
      let hits := parts.matchingMounts test q
      match q.unit with
      | .path => hits.length
      | .asset => (hits.map (key ∘ Prod.snd)).eraseDups.length := rfl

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

inductive MountChangeIssue (I S R C : Type) where
  | before (issue : MountIssue I S R)
  | after (issue : MountIssue I S R)
  | comparison (issue : MountPairIssue I S C)
  deriving DecidableEq, Repr

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)
    (test : R → Asset I D → Asset I D → Bool)

private def checkPair (after : Assembly I S D) (pair : MountPair I S R) : List (MountPairIssue I S R) :=
  let l := pair.left
  let r := pair.right
  match parts.resolve l.root l.path, after.resolve r.root r.path with
  | none, none => [.missingLeft l r, .missingRight l r]
  | none, some _ => [.missingLeft l r]
  | some _, none => [.missingRight l r]
  | some a, some b =>
    (pair.rules.filter fun rule => !test rule a b).map (.rejected l r a.id b.id ·)

/-- Compare mounted assets in the supplied direction. Both paths must resolve,
even when the pair has no rules. Structural errors take precedence. -/
def auditPairs (pairs : List (MountPair I S R)) : List (MountPairIssue I S R) :=
  match parts.issues with
  | [] => pairs.flatMap (parts.checkPair test parts)
  | errors => errors.map .invalid

def MeetsAcross (after : Assembly I S D) (pair : MountPair I S R) : Prop :=
  ∃ a b, parts.resolve pair.left.root pair.left.path = some a ∧
    after.resolve pair.right.root pair.right.path = some b ∧
    ∀ r ∈ pair.rules, test r a b

def MeetsPair (pair : MountPair I S R) : Prop := parts.MeetsAcross test parts pair

private theorem checkPair_iff (after : Assembly I S D) (pair : MountPair I S R) :
    parts.checkPair test after pair = [] ↔ parts.MeetsAcross test after pair := by
  unfold checkPair MeetsAcross
  dsimp only
  cases parts.resolve pair.left.root pair.left.path <;>
    cases after.resolve pair.right.root pair.right.path <;>
      simp [List.filter_eq_nil_iff]

theorem auditPairs_iff (pairs : List (MountPair I S R)) :
    parts.auditPairs test pairs = [] ↔
      parts.issues = [] ∧ ∀ pair ∈ pairs, parts.MeetsPair test pair := by
  unfold auditPairs MeetsPair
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

variable {B : Type} (after : Assembly I S D) (accept : B → Asset I D → Bool)
  (beforeRules afterRules : List (MountSpec I S B)) (pairs : List (MountPair I S R))

/-- Audit each snapshot once. Compare earlier left paths against later
right paths only after both snapshots satisfy their own rules. -/
def auditChange : List (MountChangeIssue I S B R) :=
  let issues := (parts.audit accept beforeRules).map MountChangeIssue.before ++
    (after.audit accept afterRules).map MountChangeIssue.after
  if issues.isEmpty then
    (pairs.flatMap (parts.checkPair test after)).map MountChangeIssue.comparison
  else issues

theorem auditChange_iff :
    parts.auditChange test after accept beforeRules afterRules pairs = [] ↔
      parts.audit accept beforeRules = [] ∧ after.audit accept afterRules = [] ∧
        ∀ pair ∈ pairs, parts.MeetsAcross test after pair := by
  unfold auditChange
  dsimp only
  split <;> simp [List.flatMap_eq_nil_iff,checkPair_iff] at * <;> grind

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

namespace Gamelib.Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)

private def branches (root : I) : List (S × I) :=
  match parts.findPart root with
  | none => []
  | some p => p.children.map fun m => (m.slot,m.child)

private theorem branch_of_child {root next : I} {slot : S}
    (hit : parts.child root slot = some next) :
    (slot,next) ∈ parts.branches root := by
  unfold child at hit
  cases h : parts.findPart root with
  | none => simp [h] at hit
  | some p =>
    cases k : p.children.find? (fun m => m.slot == slot) with
    | none => simp [h,k] at hit
    | some m =>
      have eq : m.slot = slot := by simpa using List.find?_some k
      simp [h,k] at hit
      rw [branches,h]
      exact List.mem_map.mpr ⟨m,List.mem_of_find?_eq_some k,by simp [eq,hit]⟩

private def walkPaths (root : I) : Nat → List (List S)
  | 0 => []
  | n+1 => (parts.branches root).flatMap fun (slot,next) =>
    [slot] :: (walkPaths next n).map (slot :: ·)

private theorem walkPaths_complete {root : I} {path : List S} {asset : Asset I D}
    (hit : parts.resolve root path = some asset) (nonempty : path ≠ []) (n : Nat)
    (bound : path.length ≤ n) : path ∈ parts.walkPaths root n := by
  induction n generalizing root path with
  | zero => simp_all
  | succ n ih =>
    cases path with
    | nil => contradiction
    | cons slot tail =>
      cases h : parts.child root slot with
      | none => simp [resolve,List.foldlM_cons,h] at hit
      | some next =>
        have rest : parts.resolve next tail = some asset := by
          simpa [resolve,List.foldlM_cons,h] using hit
        rw [walkPaths]
        refine List.mem_flatMap.mpr ⟨(slot,next),parts.branch_of_child h,?_⟩
        by_cases empty : tail = []
        · simp [empty]
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨tail,ih rest empty (by simpa using bound),rfl⟩)

/-- Enumerate placements below a root in slot order. Skip invalid assemblies
before expanding shared subtrees. The root itself is excluded. -/
def attachmentPaths (root : I) : List (MountPath I S) :=
  if parts.issues = [] then
    (parts.walkPaths root parts.length).map fun path => ⟨root,path⟩
  else []

theorem attachmentPaths_complete {root : I} {path : List S} {asset : Asset I D}
    (valid : parts.issues = []) (hit : parts.resolve root path = some asset)
    (nonempty : path ≠ []) (bound : path.length ≤ parts.length) :
    ⟨root,path⟩ ∈ parts.attachmentPaths root := by
  rw [attachmentPaths,ite_eq_left valid]
  exact List.mem_map.mpr ⟨path,parts.walkPaths_complete hit nonempty _ bound,rfl⟩

omit [DecidableEq S] in
private theorem walkPaths_bound {root : I} {path : List S} {n : Nat}
    (mem : path ∈ parts.walkPaths root n) : path ≠ [] ∧ path.length ≤ n := by
  induction n generalizing root path with
  | zero => simp [walkPaths] at mem
  | succ n ih =>
    rw [walkPaths] at mem
    obtain ⟨⟨slot,next⟩,_,h⟩ := List.mem_flatMap.mp mem
    rcases List.mem_cons.mp h with rfl | more
    · simp
    · obtain ⟨tail,sub,rfl⟩ := List.mem_map.mp more
      simpa using (ih sub).2

theorem attachmentPaths_bound {root : I} {p : MountPath I S}
    (mem : p ∈ parts.attachmentPaths root) :
    parts.issues = [] ∧ p.root = root ∧ p.path ≠ [] ∧ p.path.length ≤ parts.length := by
  unfold attachmentPaths at mem
  split at mem
  · obtain ⟨path,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨by assumption,rfl,parts.walkPaths_bound h⟩
  · contradiction

end Gamelib.Assembly
