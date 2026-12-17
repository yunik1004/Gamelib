import Gamelib.Presentation.ContentRepair.Repair
import Gamelib.Presentation.Representation.Color

/-! Choose a single RGB value per asset across all paths that share it. -/

namespace Gamelib.Assembly
variable {I S G M : Type}
  (parts : Assembly I S (Visual G M RGB))

/-- Replace RGB values by ID and current appearance. Keep each asset's identity,
intent, geometry, material and attachments. -/
def mapColors (paint : I → Visual G M RGB → RGB) :=
  parts.mapContent fun i v => { v with color := paint i v }

variable [DecidableEq I] [DecidableEq S] [DecidableEq G] [DecidableEq M]
  (specs : List (MountSpec I S (VisualRule I G M RGB)))

/-- For each shared asset, choose the closest color
satisfying all of its rules. Keep the old color if no solution exists, so
the final audit reports the unmet requirements on the original asset. -/
@[macro_inline] def proposedColors : I → Visual G M RGB → RGB :=
  let rows := parts.resolvedSpecs specs
  fun id look =>
    let rules := (rulesForAsset rows id).map Prod.snd
    -- Visual rules read only the ID and the appearance.
    (VisualRule.repairColor? rules ⟨id,"",look⟩).getD look.color

/-- Return a fully audited assembly or the issues remaining after independent
color repairs. Resolve paths once for selection, then audit the revised assembly. -/
def repairColors :
    Except (List (MountIssue I S (VisualRule I G M RGB))) (Assembly I S (Visual G M RGB)) :=
  let out := parts.mapColors (parts.proposedColors specs)
  match out.audit VisualRule.accepts specs with
  | [] => .ok out
  | issues => .error issues

theorem repairColors_eq_ok_iff (out : Assembly I S (Visual G M RGB)) :
    parts.repairColors specs = .ok out ↔
      out = parts.mapColors (parts.proposedColors specs) ∧
      out.audit VisualRule.accepts specs = [] := by
  unfold repairColors
  dsimp only
  split <;> simp <;> grind

private theorem propose (a : Asset I (Visual G M RGB)) (c : RGB)
    (valid : ∀ r ∈ parts.sharedRules specs a.id, VisualRule.accepts r (a.recolor c)) :
    (∀ r ∈ parts.sharedRules specs a.id,
      VisualRule.accepts r (a.recolor (parts.proposedColors specs a.id a.content))) ∧
    a.content.color.distanceSq (parts.proposedColors specs a.id a.content) ≤
      a.content.color.distanceSq c := by
  let rules := parts.sharedRules specs a.id
  let base := { a with intent := "" }
  have same (r : VisualRule I G M RGB) (d : RGB) :
      r.accepts (base.recolor d) = r.accepts (a.recolor d) := by cases r <;> rfl
  have ok : rules.all (·.accepts (base.recolor c)) = true :=
    List.all_eq_true.mpr fun r mem => (same r c).trans (valid r mem)
  have spec := VisualRule.repairColor?_spec rules base
  have eq : parts.proposedColors specs a.id a.content =
      -- Visual rules depend only on the ID and appearance.
  (VisualRule.repairColor? rules base).getD a.content.color := rfl
  cases hit : VisualRule.repairColor? rules base with
  | none =>
    rw [hit] at spec
    exact Bool.noConfusion (ok.symm.trans (spec c))
  | some d =>
    rw [hit] at spec
    rw [eq,hit]
    exact ⟨fun r mem => (same r d).symm.trans (List.all_eq_true.mp spec.1 r mem),spec.2 c ok⟩

variable (paint : I → Visual G M RGB → RGB)
  (valid : (parts.mapColors paint).audit VisualRule.accepts specs = [])

include valid in
/-- No successful recoloring moves any individual asset a shorter squared RGB distance. -/
theorem proposedColors_minimal (a : Asset I (Visual G M RGB))
    (found : parts.resolve a.id [] = some a) :
    a.content.color.distanceSq (parts.proposedColors specs a.id a.content) ≤
      a.content.color.distanceSq (paint a.id a.content) := by
  rw [mapColors,audit_mapContent_shared_iff] at valid
  exact (parts.propose specs a _ (valid.2 a found)).2

/-- Failure excludes all RGB-only edits, including colors outside any supplied palette. -/
theorem repairColors_iff :
    (∃ out, parts.repairColors specs = .ok out) ↔
    ∃ f, (parts.mapColors f).audit VisualRule.accepts specs = [] := by
  constructor
  · rintro ⟨out,ok⟩
    obtain ⟨rfl,pass⟩ := (parts.repairColors_eq_ok_iff specs out).mp ok
    exact ⟨_,pass⟩
  · rintro ⟨f,pass⟩
    refine ⟨_,(parts.repairColors_eq_ok_iff specs _).mpr ⟨rfl,?_⟩⟩
    rw [mapColors,audit_mapContent_shared_iff] at pass ⊢
    exact ⟨pass.1,fun a found => (parts.propose specs a _ (pass.2 a found)).1⟩

/-- An error lists the remaining audit failures, in audit order. -/
theorem repairColors_eq_error_iff (issues : List (MountIssue I S (VisualRule I G M RGB))) :
    parts.repairColors specs = .error issues ↔
      issues ≠ [] ∧
      (parts.mapColors (parts.proposedColors specs)).audit VisualRule.accepts specs = issues := by
  unfold repairColors
  dsimp only
  split <;> simp <;> grind

include valid in
/-- Every mount path keeps the same asset and receives a color at least as close
to the original as the color in any other passing recoloring. -/
theorem repairColors_resolve {out : Assembly I S (Visual G M RGB)}
    (ok : parts.repairColors specs = .ok out)
    {root : I} {path : List S} {a : Asset I (Visual G M RGB)}
    (hit : parts.resolve root path = some a) :
    ∃ c, out.resolve root path = some (a.recolor c) ∧
      a.content.color.distanceSq c ≤ a.content.color.distanceSq (paint a.id a.content) := by
  obtain ⟨rfl,_⟩ := (parts.repairColors_eq_ok_iff specs out).mp ok
  have found : parts.resolve a.id [] = some a := by
    simpa using (parts.resolve_append hit []).symm.trans (by simpa using hit)
  refine ⟨_,?_,parts.proposedColors_minimal specs paint valid a found⟩
  rw [mapColors,resolve_mapContent,hit]
  rfl

/-- An assembly that already passes the audit needs no changes. -/
theorem repairColors_unchanged (valid : parts.audit VisualRule.accepts specs = []) :
    parts.repairColors specs = .ok parts := by
  refine (parts.repairColors_eq_ok_iff specs parts).mpr ⟨?_,valid⟩
  have unique := parts.ids_nodup ((parts.audit_iff _ _).mp valid).1
  let keep := fun (_ : I) (v : Visual G M RGB) => v.color
  have clean : (parts.mapColors keep).audit VisualRule.accepts specs = [] := by
    simpa only [mapColors,keep,mapContent_id] using valid
  refine (List.map_id parts).symm.trans (List.map_congr_left ?_)
  intro p mem
  have found : parts.resolve p.asset.id [] = some p.asset := by
    simp [resolve,parts.findPart_of_mem unique p mem]
  have bound := parts.proposedColors_minimal specs keep clean p.asset found
  dsimp only [keep] at bound
  rw [(RGB.distanceSq_eq_zero p.asset.content.color p.asset.content.color).mpr rfl,
    Nat.le_zero,RGB.distanceSq_eq_zero] at bound
  dsimp only [id]
  rw [← bound]

end Gamelib.Assembly
