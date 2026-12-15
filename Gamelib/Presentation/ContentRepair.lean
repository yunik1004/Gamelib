import Gamelib.Core.Foundation
import Gamelib.Core.Pareto
import Gamelib.Presentation.Assembly

namespace Gamelib.Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (test : R → Asset I D → Bool)
  (options : I → D → List D) (specs : List (MountSpec I S R))

-- Resolve each request once. The final audit handles missing paths and slot restrictions.
private def requests :=
  specs.filterMap fun s => (parts.resolve s.root s.path).map fun a => (a,s.rules)

private def fits (rows : List (Asset I D × List R)) (i : I) (value : D) :=
  rows.all fun (a,rules) => a.id != i || rules.all fun r => test r {a with content := value}

private def selectContent (rows : List (Asset I D × List R)) (i : I) (old : D) :=
  if fits test rows i old then old
  else ((options i old).find? (fits test rows i)).getD old

omit [DecidableEq S] in
private theorem selectContent_allowed (rows : List (Asset I D × List R)) (i : I) (old : D) :
    selectContent test options rows i old = old ∨
      selectContent test options rows i old ∈ options i old := by
  unfold selectContent
  split
  · exact Or.inl rfl
  cases h : (options i old).find? (fits test rows i) with
  | none => exact Or.inl rfl
  | some d => exact Or.inr (List.mem_of_find?_eq_some h)

omit [DecidableEq S] in
private theorem selectContent_fits (rows : List (Asset I D × List R)) {i : I} {old d : D}
    (allowed : d = old ∨ d ∈ options i old) (hit : fits test rows i d) :
    fits test rows i (selectContent test options rows i old) := by
  unfold selectContent
  split
  · assumption
  rcases allowed with rfl|listed
  · contradiction
  cases h : (options i old).find? (fits test rows i) with
  | none => exact False.elim (List.find?_eq_none.mp h _ listed hit)
  | some d => exact List.find?_some h

/-- Keep each compliant payload. Otherwise try replacements in order, checking
all paths to its ID together. Return the assembly only if the full audit passes. -/
def repairContent : Except (List (MountIssue I S R)) (Assembly I S D) :=
  let rows := parts.requests specs
  let updated := parts.mapContent (selectContent test options rows)
  match updated.audit test specs with
  | [] => .ok updated
  | issues => .error issues

private theorem audit_content (edit : I → D → D) :
    (parts.mapContent edit).audit test specs = [] ↔
      parts.audit (fun _ _ => true) specs = [] ∧
      ∀ row ∈ parts.requests specs, ∀ r ∈ row.2,
        test r {row.1 with content := edit row.1.id row.1.content} := by
  rw [audit_iff,audit_iff,issues_mapContent]
  simp only [requests,List.forall_mem_filterMap,Option.map_eq_some_iff]
  constructor
  · rintro ⟨valid,ok⟩
    refine ⟨⟨valid,?_⟩,?_⟩
    · intro s mem
      obtain ⟨p,found,_,slots⟩ := ok s mem
      rw [child_mapContent] at found
      cases h : s.path.foldlM parts.child s.root with
      | none => simp [h] at found
      | some id =>
        simp only [h,Option.bind_some,findPart_mapContent,Option.map_eq_some_iff] at found
        obtain ⟨q,hq,rfl⟩ := found
        exact ⟨q,by simp [h,hq],fun _ _ => rfl,slots⟩
    · intro s mem row hit
      obtain ⟨a,ha,rfl⟩ := hit
      obtain ⟨b,hb,all⟩ := (parts.mapContent edit).audit_resolves test
        (((parts.mapContent edit).audit_iff test specs).mpr
          ⟨by rwa [issues_mapContent],ok⟩) mem
      rw [resolve_mapContent,ha,Option.map_some] at hb
      cases hb
      exact all
  · rintro ⟨⟨valid,ok⟩,all⟩
    refine ⟨valid,?_⟩
    intro s mem
    obtain ⟨p,found,_,slots⟩ := ok s mem
    have hit : parts.resolve s.root s.path = some p.asset := by
      unfold resolve
      cases h : s.path.foldlM parts.child s.root with
      | none => simp [h] at found
      | some id =>
        simp [h] at found
        simp [found]
    refine ⟨{p with asset := {p.asset with content := edit p.asset.id p.asset.content}},?_,
      all s mem (p.asset,s.rules) ⟨_,hit,rfl⟩,slots⟩
    rw [child_mapContent]
    cases h : s.path.foldlM parts.child s.root with
    | none => simp [h] at found
    | some id =>
      simp [h] at found
      simp [findPart_mapContent,found]

private theorem request_root {row : Asset I D × List R} (mem : row ∈ parts.requests specs) :
    parts.resolve row.1.id [] = some row.1 := by
  obtain ⟨s,_,h⟩ := List.mem_filterMap.mp mem
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  simpa using (parts.resolve_append ha []).symm.trans (by simpa using ha)

private theorem fits_iff (edit : I → D → D) :
    (parts.mapContent edit).audit test specs = [] ↔
      parts.audit (fun _ _ => true) specs = [] ∧
      ∀ row ∈ parts.requests specs,
        fits test (parts.requests specs) row.1.id (edit row.1.id row.1.content) := by
  rw [audit_content]
  apply and_congr_right
  intro _
  constructor
  · intro ok row mem
    apply List.all_eq_true.mpr
    rintro ⟨a,rules⟩ h
    by_cases eq : a.id = row.1.id
    · have same : a = row.1 := by
        have ha := parts.request_root specs h
        simp only [eq] at ha
        exact Option.some.inj (ha.symm.trans (parts.request_root specs mem))
      simpa [same] using ok (a,rules) h
    · simp [eq]
  · intro ok row mem
    have yes := List.all_eq_true.mp (ok row mem) row mem
    simpa using yes

/-- The returned changes use only listed values and preserve all untouched fields. -/
theorem repairContent_sound {updated : Assembly I S D}
    (ok : parts.repairContent test options specs = .ok updated) :
    updated.audit test specs = [] ∧
      ∃ edit : I → D → D, updated = parts.mapContent edit ∧
        ∀ i old, edit i old = old ∨ edit i old ∈ options i old := by
  unfold repairContent at ok
  dsimp only at ok
  split at ok
  · cases ok
    exact ⟨by assumption,selectContent test options (parts.requests specs),rfl,
      selectContent_allowed test options _⟩
  · contradiction

/-- Given any permitted repair, the search succeeds. Every payload kept by
that repair also stays unchanged in the result. -/
theorem repairContent_complete (edit : I → D → D)
    (allowed : ∀ i old, edit i old = old ∨ edit i old ∈ options i old)
    (valid : (parts.mapContent edit).audit test specs = []) :
    ∃ result : I → D → D,
      parts.repairContent test options specs = .ok (parts.mapContent result) ∧
      ∀ a : Asset I D, parts.resolve a.id [] = some a →
        edit a.id a.content = a.content → result a.id a.content = a.content := by
  obtain ⟨clean,pass⟩ := (parts.fits_iff test specs edit).mp valid
  let rows := parts.requests specs
  let selected := selectContent test options rows
  have good : (parts.mapContent selected).audit test specs = [] := by
    refine (parts.fits_iff test specs selected).mpr ⟨clean,?_⟩
    intro row mem
    exact selectContent_fits test options rows (allowed _ _) (pass row mem)
  refine ⟨selected,?_,?_⟩
  · unfold repairContent
    dsimp only
    rw [good]
  intro a found unchanged
  have keep : fits test rows a.id a.content := by
    apply List.all_eq_true.mpr
    rintro ⟨x,rules⟩ mem
    by_cases eq : x.id = a.id
    · have hx := parts.request_root specs mem
      simp only [eq] at hx
      have same : x = a := Option.some.inj (hx.symm.trans found)
      subst x
      have ok := pass (a,rules) mem
      simp only [unchanged] at ok
      exact List.all_eq_true.mp ok _ mem
    · simp [eq]
  exact ite_eq_left keep

/-- A failure rules out every combination of the original and listed payloads. -/
theorem repairContent_iff :
    (∃ updated, parts.repairContent test options specs = .ok updated) ↔
    ∃ edit : I → D → D, (∀ i old, edit i old = old ∨ edit i old ∈ options i old) ∧
      (parts.mapContent edit).audit test specs = [] := by
  constructor
  · rintro ⟨updated,ok⟩
    obtain ⟨valid,edit,rfl,allowed⟩ := parts.repairContent_sound test options specs ok
    exact ⟨edit,allowed,valid⟩
  · rintro ⟨edit,allowed,valid⟩
    obtain ⟨_,ok,_⟩ := parts.repairContent_complete test options specs edit allowed valid
    exact ⟨_,ok⟩

/-- A shared asset and the individual rules that cannot be satisfied together. -/
structure ContentConflict (I S D R : Type) where
  asset : Asset I D
  rules : List (MountPath I S × R)
  deriving DecidableEq, Repr

private def indexed :=
  specs.filterMap fun s => (parts.resolve s.root s.path).map fun a => (a,s)

private def forAsset (rows : List (Asset I D × MountSpec I S R)) (id : I) :=
  rows.flatMap fun (a,s) =>
    if a.id = id then s.rules.map fun r => (MountPath.mk s.root s.path,r) else []

/-- All rules on paths resolving to this ID, in specification order. -/
def contentRules (id : I) := forAsset (parts.indexed specs) id

/-- A single original or listed payload satisfies every rule in the list. -/
def CompatibleContent (a : Asset I D) (rules : List (MountPath I S × R)) : Prop :=
  ∃ d ∈ a.content :: options a.id a.content, ∀ r ∈ rules, test r.2 {a with content := d}

private def compatible (a : Asset I D) (rules : List (MountPath I S × R)) :=
  (a.content :: options a.id a.content).any fun d =>
    rules.all fun r => test r.2 {a with content := d}

omit [DecidableEq I] [DecidableEq S] in
private theorem compatible_iff (a : Asset I D) (rules : List (MountPath I S × R)) :
    compatible test options a rules ↔ CompatibleContent test options a rules := by
  simp [compatible,CompatibleContent,List.any_eq_true]

private def conflictAt (rows : List (Asset I D × MountSpec I S R)) (id : I) :
    Option (ContentConflict I S D R) := do
  let a ← parts.resolve id []
  let rules := forAsset rows id
  if compatible test options a rules then none
  else some ⟨a,Assignment.isolate (compatible test options a) rules⟩

/-- Report structural and path errors first. Otherwise return one irreducible
set of conflicting rules per unrepairable asset, in first reference order. -/
def contentConflicts : Except (List (MountIssue I S R)) (List (ContentConflict I S D R)) :=
  match parts.audit (fun _ _ => true) specs with
  | [] =>
    let rows := parts.indexed specs
    .ok ((rows.map (·.1.id)).eraseDups.filterMap (parts.conflictAt test options rows))
  | errors => .error errors

theorem contentConflicts_minimal {reports : List (ContentConflict I S D R)}
    (ok : parts.contentConflicts test options specs = .ok reports)
    {c : ContentConflict I S D R} (mem : c ∈ reports) :
    c.rules.Sublist (parts.contentRules specs c.asset.id) ∧
      ¬ CompatibleContent test options c.asset c.rules ∧
      ∀ ys, ys.Sublist c.rules → ys.length < c.rules.length →
        CompatibleContent test options c.asset ys := by
  unfold contentConflicts at ok
  split at ok
  case h_2 => contradiction
  cases ok
  obtain ⟨id,_,hit⟩ := List.mem_filterMap.mp mem
  unfold conflictAt at hit
  cases h : parts.resolve id [] with
  | none => simp [h] at hit
  | some a =>
    have eq : a.id = id := by
      cases hp : parts.findPart id with
      | none => simp [resolve,hp] at h
      | some p =>
        simp [resolve,hp] at h
        rw [← h]
        simpa using List.find?_some hp
    subst id
    simp only [h,bind,Option.bind] at hit
    split at hit
    · contradiction
    rename_i no
    cases hit
    exact Assignment.isolate_spec _ (CompatibleContent test options a)
      (compatible_iff test options a) (by
        rintro xs ys sub ⟨d,m,all⟩
        exact ⟨d,m,fun r hr => all r (sub.subset hr)⟩) _
      (fun yes => no ((compatible_iff test options a _).mpr yes))

private theorem indexed_mem (a : Asset I D) (s : MountSpec I S R) :
    (a,s) ∈ parts.indexed specs ↔ s ∈ specs ∧ parts.resolve s.root s.path = some a := by
  simp [indexed,List.mem_filterMap]
  grind

private theorem fits_rules {row : Asset I D × List R} (mem : row ∈ parts.requests specs)
    (d : D) :
    fits test (parts.requests specs) row.1.id d ↔
      ∀ r ∈ parts.contentRules specs row.1.id, test r.2 {row.1 with content := d} := by
  constructor
  · intro ok r hr
    obtain ⟨⟨a,s⟩,m,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨ms,h⟩ := (parts.indexed_mem specs a s).mp m
    dsimp only at hr
    split at hr
    case isFalse => contradiction
    rename_i eq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    have ma : (a,s.rules) ∈ parts.requests specs :=
      List.mem_filterMap.mpr ⟨s,ms,by simp [h]⟩
    have ha := parts.request_root specs ma
    simp only [eq] at ha
    have same := Option.some.inj (ha.symm.trans (parts.request_root specs mem))
    have yes := List.all_eq_true.mp ok _ ma
    simp [same] at yes
    exact yes x hx
  · intro ok
    apply List.all_eq_true.mpr
    intro entry m
    obtain ⟨s,ms,h⟩ := List.mem_filterMap.mp m
    obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp h
    by_cases eq : a.id = row.1.id
    · have ha := parts.request_root specs m
      simp only [eq] at ha
      have same := Option.some.inj (ha.symm.trans (parts.request_root specs mem))
      simp [same]
      intro x hx
      exact ok (⟨s.root,s.path⟩,x) (List.mem_flatMap.mpr
        ⟨(a,s),(parts.indexed_mem specs a s).mpr ⟨ms,found⟩,by simp [eq,hx]⟩)
    · simp [eq]

private theorem no_conflicts :
    parts.contentConflicts test options specs = .ok [] ↔
      parts.audit (fun _ _ => true) specs = [] ∧
      ∀ row ∈ parts.requests specs,
        CompatibleContent test options row.1 (parts.contentRules specs row.1.id) := by
  unfold contentConflicts
  cases h : parts.audit (fun _ _ => true) specs with
  | cons => simp
  | nil =>
    simp only [Except.ok.injEq,List.filterMap_eq_nil_iff,List.mem_eraseDups,true_and]
    constructor
    · intro ok row m
      have root := parts.request_root specs m
      obtain ⟨s,ms,f⟩ := List.mem_filterMap.mp m
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp f
      have hit := ok a.id (List.mem_map.mpr ⟨(a,s),(parts.indexed_mem specs a s).mpr ⟨ms,ha⟩,rfl⟩)
      simp only at root
      simpa [conflictAt,root,compatible_iff,contentRules] using hit
    · intro ok id m
      obtain ⟨⟨a,s⟩,ma,rfl⟩ := List.mem_map.mp m
      obtain ⟨ms,h⟩ := (parts.indexed_mem specs a s).mp ma
      have mr : (a,s.rules) ∈ parts.requests specs :=
        List.mem_filterMap.mpr ⟨s,ms,by simp [h]⟩
      have root := parts.request_root specs mr
      simp only at root
      simp [conflictAt,root,compatible_iff]
      exact ok _ mr

/-- A clean report is equivalent to the existence of a successful repair. -/
theorem contentConflicts_iff :
    parts.contentConflicts test options specs = .ok [] ↔
      ∃ updated, parts.repairContent test options specs = .ok updated := by
  rw [no_conflicts,repairContent_iff]
  constructor
  · rintro ⟨valid,all⟩
    let rows := parts.requests specs
    refine ⟨selectContent test options rows,selectContent_allowed test options rows,?_⟩
    refine (parts.fits_iff test specs _).mpr ⟨valid,?_⟩
    intro row mem
    obtain ⟨d,m,yes⟩ := all row mem
    exact selectContent_fits test options rows (List.mem_cons.mp m)
      ((parts.fits_rules test specs mem d).mpr yes)
  · rintro ⟨edit,allowed,valid⟩
    obtain ⟨clean,all⟩ := (parts.fits_iff test specs edit).mp valid
    exact ⟨clean,fun row mem => ⟨_,List.mem_cons.mpr (allowed _ _),
      (parts.fits_rules test specs mem _).mp (all row mem)⟩⟩

/-- A proposed payload and all path-specific rules that it would violate. -/
structure ContentAlternative (I S D R : Type) where
  value : D
  rejected : List (MountPath I S × R)
  deriving DecidableEq, Repr

private def evaluateContent (a : Asset I D) (rules : List (MountPath I S × R)) (d : D) :
    ContentAlternative I S D R :=
  ⟨d,rules.filter fun r => !test r.2 {a with content := d}⟩

variable [DecidableEq R]

private def noMore (x y : ContentAlternative I S D R) :=
  decide (x.rejected ⊆ y.rejected)

/-- Compare the original and listed payloads on all paths to one asset. Keep
one representative per inclusion-minimal set of rejected rules. Prefer the
original, then earlier options, when the rejected sets agree. -/
def contentAlternatives (id : I) :
    Except (List (MountIssue I S R)) (List (ContentAlternative I S D R)) :=
  match parts.audit (fun _ _ => true) specs with
  | [] =>
    match parts.resolve id [] with
    | none => .error [.atPath id [] (.missingPart id)]
    | some a =>
      let rules := parts.contentRules specs id
      let rows := (a.content :: options id a.content).map (evaluateContent test a rules)
      .ok (Pareto.frontier noMore rows.reverse).reverse
  | errors => .error errors

/-- Every row states exactly which rules fail. Every supplied choice has a
representative failing a subset of its rules, and no two rows subsume each other. -/
theorem contentAlternatives_spec {id : I} {rows : List (ContentAlternative I S D R)}
    (ok : parts.contentAlternatives test options specs id = .ok rows) :
    ∃ a, parts.resolve id [] = some a ∧
      (∀ row ∈ rows, row.value ∈ a.content :: options id a.content ∧
        row.rejected = (parts.contentRules specs id).filter
          (fun r => !test r.2 {a with content := row.value})) ∧
      (∀ d ∈ a.content :: options id a.content, ∃ row ∈ rows,
        ∀ r ∈ row.rejected, ¬test r.2 {a with content := d}) ∧
      ∀ x ∈ rows, ∀ y ∈ rows, x.rejected ⊆ y.rejected → x = y := by
  unfold contentAlternatives at ok
  split at ok
  case h_2 => contradiction
  split at ok
  case h_1 => contradiction
  rename_i a found
  cases ok
  let inputs := a.content :: options id a.content
  let ratings := inputs.map (evaluateContent test a (parts.contentRules specs id))
  refine ⟨a,found,?_,?_,?_⟩
  · intro row mem
    have h := Pareto.subset noMore ratings.reverse (List.mem_reverse.mp mem)
    obtain ⟨d,m,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    exact ⟨m,rfl⟩
  · intro d m
    have h : evaluateContent test a (parts.contentRules specs id) d ∈ ratings :=
      List.mem_map_of_mem m
    obtain ⟨row,mem,le⟩ := Pareto.covers noMore
      (fun _ => decide_eq_true (List.Subset.refl _))
      (fun x y => decide_eq_true (List.Subset.trans (of_decide_eq_true x) (of_decide_eq_true y)))
      ratings.reverse _ (List.mem_reverse.mpr h)
    refine ⟨row,List.mem_reverse.mpr mem,?_⟩
    intro r hr
    have sub := of_decide_eq_true le
    simpa using (List.mem_filter.mp (sub hr)).2
  · intro x hx y hy sub
    exact Pareto.eq_of_better noMore (List.mem_reverse.mp hx) (List.mem_reverse.mp hy)
      (decide_eq_true sub)

/-- A proposed set of exceptions suffices for this asset exactly when it
contains every rejection of at least one returned row. -/
theorem contentAlternatives_waive {id : I} {rows : List (ContentAlternative I S D R)}
    (ok : parts.contentAlternatives test options specs id = .ok rows)
    {a : Asset I D} (found : parts.resolve id [] = some a)
    (waived : List (MountPath I S × R)) :
    (∃ row ∈ rows, row.rejected ⊆ waived) ↔
      ∃ d ∈ a.content :: options id a.content, ∀ r ∈ parts.contentRules specs id,
        r ∉ waived → test r.2 {a with content := d} := by
  obtain ⟨other,h,exactRows,covers,_⟩ := parts.contentAlternatives_spec test options specs ok
  rw [found] at h
  cases h
  constructor
  · rintro ⟨row,m,sub⟩
    obtain ⟨choice,eq⟩ := exactRows row m
    refine ⟨row.value,choice,?_⟩
    intro r mem required
    rw [eq] at sub
    apply Classical.byContradiction
    intro bad
    exact required (sub (List.mem_filter.mpr ⟨mem,by simp [bad]⟩))
  · rintro ⟨d,m,pass⟩
    obtain ⟨row,mem,rejected⟩ := covers d m
    refine ⟨row,mem,?_⟩
    intro r hr
    have all := (exactRows row mem).2
    have listed : r ∈ parts.contentRules specs id := by
      rw [all] at hr
      exact (List.mem_filter.mp hr).1
    exact Classical.byContradiction fun h => rejected r hr (pass r listed h)

end Gamelib.Assembly

namespace Gamelib

/-- An exception to one rule at one path, tied to the expected asset ID. -/
structure MountWaiver (I S R : Type) where
  id : I
  target : MountPath I S
  rule : R
  deriving DecidableEq, Repr

/-- Exceptions grouped by their effect on the current assembly. -/
structure WaiverReview (I S R : Type) where
  active : List (MountWaiver I S R)
  satisfied : List (MountWaiver I S R)
  stale : List (MountWaiver I S R)
  deriving Repr, DecidableEq

def MountWaiver.rejection {I S R : Type} (w : MountWaiver I S R) : MountIssue I S R :=
  .atPath w.target.root w.target.path (.rejected w.id w.rule)

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S] [DecidableEq R]
  (parts : Assembly I S D) (test : R → Asset I D → Bool)
  (options : I → D → List D) (specs : List (MountSpec I S R))
  (waivers : List (MountWaiver I S R))

/-- Proposed exceptions for a row from contentAlternatives on the given ID. -/
def ContentAlternative.proposedWaivers (row : ContentAlternative I S D R) (id : I) :=
  row.rejected.map fun (path,r) => MountWaiver.mk id path r

private def requiredRule (root : I) (path : List S) (id : I) (r : R) :=
  !waivers.contains ⟨id,⟨root,path⟩,r⟩

/-- Check all requirements except explicitly waived rejections at matching IDs. -/
def auditWithWaivers :=
  (parts.audit test specs).filter fun issue => match issue with
    | .atPath root path (.rejected i r) => requiredRule waivers root path i r
    | _ => true

theorem mem_auditWithWaivers (issue : MountIssue I S R) :
    issue ∈ parts.auditWithWaivers test specs waivers ↔ issue ∈ parts.audit test specs ∧
      match issue with
      | .atPath root path (.rejected i r) => ⟨i,⟨root,path⟩,r⟩ ∉ waivers
      | _ => True := by
  cases issue with
  | invalid => simp [auditWithWaivers]
  | atPath root path failure => cases failure <;> simp [auditWithWaivers,requiredRule]

/-- Exceptions whose path no longer resolves to the intended asset or whose
rule no longer occurs there. Inspect structural errors with auditWithWaivers. -/
def staleWaivers :=
  let rows := parts.indexed specs
  waivers.filter fun w => !(forAsset rows w.id).contains (w.target,w.rule)

theorem mem_staleWaivers (w : MountWaiver I S R) :
    w ∈ parts.staleWaivers specs waivers ↔ w ∈ waivers ∧
      (w.target,w.rule) ∉ parts.contentRules specs w.id := by
  simp [staleWaivers,contentRules]

theorem waiver_current {w : MountWaiver I S R} (listed : w ∈ waivers) :
    w ∉ parts.staleWaivers specs waivers ↔
      (∃ a, parts.resolve w.target.root w.target.path = some a ∧ a.id = w.id) ∧
      ∃ s ∈ specs, s.root = w.target.root ∧ s.path = w.target.path ∧ w.rule ∈ s.rules := by
  simp [mem_staleWaivers,listed]
  constructor
  · intro mem
    obtain ⟨⟨a,s⟩,m,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨ms,found⟩ := (parts.indexed_mem specs a s).mp m
    dsimp only at hit
    split at hit
    case isFalse => contradiction
    rename_i same
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp hit
    obtain ⟨path,rule⟩ := Prod.mk.inj eq
    rw [← path,← rule]
    exact ⟨⟨a,found,same⟩,s,ms,rfl,rfl,mr⟩
  · rintro ⟨⟨a,found,same⟩,s,ms,root,path,rule⟩
    refine List.mem_flatMap.mpr ⟨(a,s),(parts.indexed_mem specs a s).mpr
      ⟨ms,by rwa [root,path]⟩,?_⟩
    simp [same,root,path,rule]

/-- Structural, path and slot errors prevent a reliable exception review. -/
def blocksReview : MountIssue I S R → Bool
  | .atPath _ _ (.rejected _ _) => false
  | _ => true

/-- Review a pre-deduplicated exception list when checking many assemblies. -/
def reviewDistinctWaivers (_unique : waivers.Nodup) : Except (List (MountIssue I S R)) (WaiverReview I S R) :=
  let issues := parts.audit test specs
  match issues.filter blocksReview with
  | [] =>
    let stale := parts.staleWaivers specs waivers
    let active := waivers.filter fun w => issues.contains w.rejection
    let satisfied := waivers.filter fun w =>
      !active.contains w && !stale.contains w
    .ok ⟨active,satisfied,stale⟩
  | errors => .error errors

/-- Classify each distinct exception once. Refuse to recommend removals when
the structure, path resolution or allowed slot checks fail. -/
def reviewWaivers :=
  parts.reviewDistinctWaivers test specs waivers.eraseDups (eraseDups_nodup _)

theorem reviewWaivers_spec {report : WaiverReview I S R}
    (ok : parts.reviewWaivers test specs waivers = .ok report) :
    parts.issues = [] ∧ report.active.Nodup ∧ report.satisfied.Nodup ∧ report.stale.Nodup ∧
    ∀ w, (w ∈ report.active ↔ w ∈ waivers ∧ w.rejection ∈ parts.audit test specs) ∧
      (w ∈ report.satisfied ↔ w ∈ waivers ∧ w ∉ report.active ∧ w ∉ report.stale) ∧
      (w ∈ report.stale ↔ w ∈ parts.staleWaivers specs waivers) := by
  unfold reviewWaivers reviewDistinctWaivers at ok
  dsimp only at ok
  split at ok
  case h_2 => contradiction
  rename_i clean
  cases ok
  have unique := eraseDups_nodup waivers
  refine ⟨?_,unique.filter _,unique.filter _,unique.filter _,?_⟩
  · cases h : parts.issues with
    | nil => rfl
    | cons => simp [audit,h,blocksReview] at clean
  · intro w
    simp [List.mem_eraseDups,staleWaivers]
    grind

theorem reviewWaivers_active {report : WaiverReview I S R}
    (ok : parts.reviewWaivers test specs waivers = .ok report) (w : MountWaiver I S R) :
    w ∈ report.active ↔ w ∈ waivers ∧ w ∉ parts.staleWaivers specs waivers ∧
      ∃ a, parts.resolve w.target.root w.target.path = some a ∧ ¬test w.rule a := by
  obtain ⟨valid,_,_,_,all⟩ := parts.reviewWaivers_spec test specs waivers ok
  rw [(all w).1,MountWaiver.rejection,mem_rejected]
  constructor
  · rintro ⟨listed,_,declared,a,found,eq,bad⟩
    exact ⟨listed,(parts.waiver_current specs waivers listed).mpr
      ⟨⟨a,found,eq⟩,declared⟩,a,found,bad⟩
  · rintro ⟨listed,current,a,found,bad⟩
    obtain ⟨⟨b,h,eq⟩,declared⟩ := (parts.waiver_current specs waivers listed).mp current
    rw [found] at h
    cases h
    exact ⟨listed,valid,declared,a,found,eq,bad⟩

theorem reviewWaivers_satisfied {report : WaiverReview I S R}
    (ok : parts.reviewWaivers test specs waivers = .ok report) (w : MountWaiver I S R) :
    w ∈ report.satisfied ↔ w ∈ waivers ∧ w ∉ parts.staleWaivers specs waivers ∧
      ∃ a, parts.resolve w.target.root w.target.path = some a ∧ test w.rule a := by
  obtain ⟨valid,_,_,_,all⟩ := parts.reviewWaivers_spec test specs waivers ok
  obtain ⟨active,satisfied,stale⟩ := all w
  rw [satisfied,stale,active,MountWaiver.rejection,mem_rejected]
  constructor
  · rintro ⟨listed,unused,current⟩
    obtain ⟨⟨a,found,eq⟩,declared⟩ := (parts.waiver_current specs waivers listed).mp current
    refine ⟨listed,current,a,found,?_⟩
    exact Classical.byContradiction fun bad =>
      unused ⟨listed,valid,declared,a,found,eq,bad⟩
  · rintro ⟨listed,current,a,found,pass⟩
    refine ⟨listed,?_,current⟩
    rintro ⟨_,_,_,b,h,_,fail⟩
    rw [found] at h
    cases h
    exact fail pass

/-- Preserving the current audit requires exactly the same exceptions on
actual rejections, regardless of duplicates and exceptions to passing rules. -/
theorem auditWithWaivers_eq_iff (other : List (MountWaiver I S R)) :
    parts.auditWithWaivers test specs waivers = parts.auditWithWaivers test specs other ↔
      ∀ w : MountWaiver I S R, w.rejection ∈ parts.audit test specs →
        (w ∈ waivers ↔ w ∈ other) := by
  constructor
  · intro same w mem
    have eq := parts.mem_auditWithWaivers test specs waivers w.rejection
    rw [same,mem_auditWithWaivers] at eq
    unfold MountWaiver.rejection at mem
    simp only [mem,true_and,MountWaiver.rejection] at eq
    change (w ∉ other ↔ w ∉ waivers) at eq
    grind
  · intro same
    apply List.filter_congr
    intro issue mem
    cases issue with
    | invalid => rfl
    | atPath root path failure =>
      cases failure with
      | rejected i r =>
        have eq := same ⟨i,⟨root,path⟩,r⟩ mem
        simp [requiredRule,eq]
      | _ => rfl

/-- The active list preserves the complete ordered report and is contained
in every exception list producing that same report for this assembly. -/
theorem reviewWaivers_minimum {report : WaiverReview I S R}
    (ok : parts.reviewWaivers test specs waivers = .ok report) :
    parts.auditWithWaivers test specs waivers = parts.auditWithWaivers test specs report.active ∧
    ∀ other, parts.auditWithWaivers test specs waivers = parts.auditWithWaivers test specs other →
      report.active ⊆ other := by
  obtain ⟨_,_,_,_,all⟩ := parts.reviewWaivers_spec test specs waivers ok
  constructor
  · apply (parts.auditWithWaivers_eq_iff test specs waivers _).mpr
    intro w mem
    simp only [(all w).1,mem,and_true]
  · intro other same w mem
    obtain ⟨listed,hit⟩ := (all w).1.mp mem
    exact ((parts.auditWithWaivers_eq_iff test specs waivers other).mp same w hit).mp listed

/-- Repair payloads under explicit exceptions. Recompute the scope of each
exception on every call so replacing a mounted ID restores its checks. -/
def repairWithWaivers :=
  parts.repairContent test options (parts.filterRules (requiredRule waivers) specs)

private theorem waived_edit (edit : I → D → D) :
    (parts.mapContent edit).audit test (parts.filterRules (requiredRule waivers) specs) =
      (parts.mapContent edit).auditWithWaivers test specs waivers := by
  rw [← parts.filterRules_mapContent _ specs edit,audit_filterRules]
  rfl

theorem repairWithWaivers_sound {updated : Assembly I S D}
    (ok : parts.repairWithWaivers test options specs waivers = .ok updated) :
    updated.auditWithWaivers test specs waivers = [] ∧
      ∃ edit : I → D → D, updated = parts.mapContent edit ∧
        ∀ i old, edit i old = old ∨ edit i old ∈ options i old := by
  obtain ⟨valid,edit,rfl,allowed⟩ := parts.repairContent_sound test options
    (parts.filterRules (requiredRule waivers) specs) ok
  rw [waived_edit] at valid
  exact ⟨valid,edit,rfl,allowed⟩

theorem repairWithWaivers_iff :
    (∃ updated, parts.repairWithWaivers test options specs waivers = .ok updated) ↔
    ∃ edit : I → D → D, (∀ i old, edit i old = old ∨ edit i old ∈ options i old) ∧
      (parts.mapContent edit).auditWithWaivers test specs waivers = [] := by
  simp only [repairWithWaivers,repairContent_iff,waived_edit]

end Assembly
end Gamelib
