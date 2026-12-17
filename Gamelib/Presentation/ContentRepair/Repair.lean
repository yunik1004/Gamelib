import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.ContentRepair.Rules

namespace Gamelib.Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (test : R → Asset I D → Bool)
  (options : I → D → List D) (specs : List (MountSpec I S R))

private def fits (rows : List (Asset I D × MountSpec I S R)) (i : I) (value : D) :=
  rows.all fun (a,s) => a.id != i || s.rules.all fun r => test r {a with content := value}

private def selectContent (rows : List (Asset I D × MountSpec I S R)) (i : I) (old : D) :=
  if fits test rows i old then old
  else ((options i old).find? (fits test rows i)).getD old

omit [DecidableEq S] in
private theorem selectContent_allowed (rows : List (Asset I D × MountSpec I S R)) (i : I) (old : D) :
    selectContent test options rows i old = old ∨
      selectContent test options rows i old ∈ options i old := by
  unfold selectContent
  split
  · exact Or.inl rfl
  cases h : (options i old).find? (fits test rows i) with
  | none => exact Or.inl rfl
  | some d => exact Or.inr (List.mem_of_find?_eq_some h)

omit [DecidableEq S] in
private theorem selectContent_fits (rows : List (Asset I D × MountSpec I S R)) {i : I} {old d : D}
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
  let rows := parts.resolvedSpecs specs
  let updated := parts.mapContent (selectContent test options rows)
  match updated.audit test specs with
  | [] => .ok updated
  | issues => .error issues

/-- An edit passes exactly when the original assembly, paths and allowed slots
are valid and the edited payload passes each rule at its resolved path. -/
theorem audit_mapContent_iff (edit : I → D → D) :
    (parts.mapContent edit).audit test specs = [] ↔
      parts.audit (fun _ _ => true) specs = [] ∧
      ∀ row ∈ parts.resolvedSpecs specs, ∀ r ∈ row.2.rules,
        test r {row.1 with content := edit row.1.id row.1.content} := by
  rw [audit_iff,audit_iff,issues_mapContent]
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
    · rintro ⟨a,s⟩ hit
      obtain ⟨mem,ha⟩ := (parts.mem_resolvedSpecs specs a s).mp hit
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
      all (p.asset,s) ((parts.mem_resolvedSpecs specs p.asset s).mpr ⟨mem,hit⟩),slots⟩
    rw [child_mapContent]
    cases h : s.path.foldlM parts.child s.root with
    | none => simp [h] at found
    | some id =>
      simp [h] at found
      simp [findPart_mapContent,found]

/-- Group requirements by asset ID. Every occurrence of an ID shares one edited
payload, including paths from different roots. Unreferenced assets have no rules. -/
theorem audit_mapContent_shared_iff (edit : I → D → D) :
    (parts.mapContent edit).audit test specs = [] ↔
      parts.audit (fun _ _ => true) specs = [] ∧
      ∀ a : Asset I D, parts.resolve a.id [] = some a →
        ∀ r ∈ parts.sharedRules specs a.id, test r {a with content := edit a.id a.content} := by
  rw [audit_mapContent_iff]
  apply and_congr_right
  intro _
  constructor
  · intro ok a found r hit
    obtain ⟨s,ms,b,seen,same,mr⟩ := (parts.mem_sharedRules specs a.id r).mp hit
    have mem := (parts.mem_resolvedSpecs specs b s).mpr ⟨ms,seen⟩
    have hb := parts.resolve_of_mem_resolvedSpecs specs mem
    simp only [same] at hb
    obtain rfl := Option.some.inj (hb.symm.trans found)
    exact ok _ mem r mr
  · rintro ok ⟨a,s⟩ mem r mr
    obtain ⟨ms,seen⟩ := (parts.mem_resolvedSpecs specs a s).mp mem
    exact ok a (parts.resolve_of_mem_resolvedSpecs specs mem) r
      ((parts.mem_sharedRules specs a.id r).mpr ⟨s,ms,a,seen,rfl,mr⟩)

private theorem fits_iff (edit : I → D → D) :
    (parts.mapContent edit).audit test specs = [] ↔
      parts.audit (fun _ _ => true) specs = [] ∧
      ∀ row ∈ parts.resolvedSpecs specs,
        fits test (parts.resolvedSpecs specs) row.1.id (edit row.1.id row.1.content) := by
  rw [audit_mapContent_iff]
  apply and_congr_right
  intro _
  constructor
  · intro ok row mem
    apply List.all_eq_true.mpr
    rintro ⟨a,rules⟩ h
    by_cases eq : a.id = row.1.id
    · have same : a = row.1 := by
        have ha := parts.resolve_of_mem_resolvedSpecs specs h
        simp only [eq] at ha
        exact Option.some.inj (ha.symm.trans (parts.resolve_of_mem_resolvedSpecs specs mem))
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
    exact ⟨by assumption,selectContent test options (parts.resolvedSpecs specs),rfl,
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
  let rows := parts.resolvedSpecs specs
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
    · have hx := parts.resolve_of_mem_resolvedSpecs specs mem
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

/-- A single original or listed payload satisfies every rule in the list. -/
def CompatibleContent (a : Asset I D) (rules : List (MountPath I S × R)) : Prop :=
  ∃ d ∈ a.content :: options a.id a.content, ∀ r ∈ rules, test r.2 {a with content := d}

private theorem fits_rules {row : Asset I D × MountSpec I S R} (mem : row ∈ parts.resolvedSpecs specs)
    (d : D) :
    fits test (parts.resolvedSpecs specs) row.1.id d ↔
      ∀ r ∈ parts.contentRules specs row.1.id, test r.2 {row.1 with content := d} := by
  constructor
  · intro ok r hr
    obtain ⟨⟨a,s⟩,m,hr⟩ := List.mem_flatMap.mp hr
    dsimp only at hr
    split at hr
    case isFalse => contradiction
    rename_i eq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    have ha := parts.resolve_of_mem_resolvedSpecs specs m
    simp only [eq] at ha
    have same := Option.some.inj (ha.symm.trans (parts.resolve_of_mem_resolvedSpecs specs mem))
    have yes := List.all_eq_true.mp ok _ m
    simp [same] at yes
    exact yes x hx
  · intro ok
    apply List.all_eq_true.mpr
    intro entry m
    obtain ⟨s,ms,h⟩ := List.mem_filterMap.mp m
    obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp h
    by_cases eq : a.id = row.1.id
    · have ha := parts.resolve_of_mem_resolvedSpecs specs m
      simp only [eq] at ha
      have same := Option.some.inj (ha.symm.trans (parts.resolve_of_mem_resolvedSpecs specs mem))
      simp [same]
      intro x hx
      exact ok (⟨s.root,s.path⟩,x) (List.mem_flatMap.mpr
        ⟨(a,s),(parts.mem_resolvedSpecs specs a s).mpr ⟨ms,found⟩,by simp [eq,hx]⟩)
    · simp [eq]

/-- A repair exists exactly when the structure passes and each referenced
asset has one payload that satisfies all its paths together. -/
theorem repairContent_iff_compatible :
    (∃ updated, parts.repairContent test options specs = .ok updated) ↔
      parts.audit (fun _ _ => true) specs = [] ∧
      ∀ row ∈ parts.resolvedSpecs specs,
        CompatibleContent test options row.1 (parts.contentRules specs row.1.id) := by
  rw [repairContent_iff,iff_comm]
  constructor
  · rintro ⟨valid,all⟩
    let rows := parts.resolvedSpecs specs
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

end Gamelib.Assembly
