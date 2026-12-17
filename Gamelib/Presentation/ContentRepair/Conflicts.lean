import Gamelib.Verification.Assignment.Isolation
import Gamelib.Core.Foundation.Lists
import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.ContentRepair.Rules
import Gamelib.Presentation.ContentRepair.Repair

namespace Gamelib.Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (test : R → Asset I D → Bool)
  (options : I → D → List D) (specs : List (MountSpec I S R))

/-- A shared asset and the individual rules that cannot be satisfied together. -/
structure ContentConflict (I S D R : Type) where
  asset : Asset I D
  rules : List (MountPath I S × R)
  deriving DecidableEq, Repr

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
  let rules := rulesForAsset rows id
  if compatible test options a rules then none
  else some ⟨a,Assignment.isolate (compatible test options a) rules⟩

/-- Report structural and path errors first. Otherwise return one irreducible
set of conflicting rules per unrepairable asset, in first reference order. -/
def contentConflicts : Except (List (MountIssue I S R)) (List (ContentConflict I S D R)) :=
  match parts.audit (fun _ _ => true) specs with
  | [] =>
    let rows := parts.resolvedSpecs specs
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

/-- A clean report is equivalent to the existence of a successful repair. -/
theorem contentConflicts_iff :
    parts.contentConflicts test options specs = .ok [] ↔
      ∃ updated, parts.repairContent test options specs = .ok updated := by
  rw [repairContent_iff_compatible]
  unfold contentConflicts
  cases h : parts.audit (fun _ _ => true) specs with
  | cons => simp
  | nil =>
    simp only [Except.ok.injEq,List.filterMap_eq_nil_iff,List.mem_eraseDups,true_and]
    constructor
    · intro ok row m
      have root := parts.resolve_of_mem_resolvedSpecs specs m
      have hit := ok row.1.id (List.mem_map.mpr ⟨row,m,rfl⟩)
      simpa [conflictAt,root,compatible_iff,contentRules] using hit
    · intro ok id m
      obtain ⟨row,ma,rfl⟩ := List.mem_map.mp m
      have root := parts.resolve_of_mem_resolvedSpecs specs ma
      simpa [conflictAt,root,compatible_iff,contentRules] using ok row ma
end Gamelib.Assembly
