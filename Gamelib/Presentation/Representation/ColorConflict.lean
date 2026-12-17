import Gamelib.Presentation.Representation.Color
import Gamelib.Verification.Assignment.Prefix

/-! Isolate rules that no recoloring can satisfy and find single-rule repairs. -/

namespace Gamelib.VisualRule

variable {I G M : Type} [DecidableEq I] [DecidableEq G] [DecidableEq M]
  (rules : List (VisualRule I G M RGB)) (asset : Asset I (Visual G M RGB))

theorem repairColor?_isSome_iff :
    (repairColor? rules asset).isSome ↔ ∃ c, rules.all (·.accepts (asset.recolor c)) := by
  have spec := repairColor?_spec rules asset
  cases hit : repairColor? rules asset <;> rw [hit] at spec
  · simp [spec]
  · exact iff_of_true rfl ⟨_,spec.1⟩

private theorem recolor_sublist {xs ys : List (VisualRule I G M RGB)} (sub : ys.Sublist xs)
    (ok : ∃ c, xs.all (·.accepts (asset.recolor c))) :
    ∃ c, ys.all (·.accepts (asset.recolor c)) := by
  obtain ⟨c,valid⟩ := ok
  exact ⟨c,List.all_eq_true.mpr fun r m => List.all_eq_true.mp valid r (sub.subset m)⟩

/-- Return the original zero-based indices of one irreducible conflict in the first
infeasible prefix. The final index identifies the rule that blocks recoloring.
Other conflicts may contain fewer rules. Return none if a color works. -/
def colorConflict? : Option (List Nat) :=
  Assignment.prefixConflict? (fun rs => repairColor? rs asset) rules

/-- No RGB value satisfies the reported rules. Every proper sublist admits a color. -/
theorem colorConflict_spec :
    let feasible := fun ids : List Nat =>
      ∃ c, (ids.filterMap fun i => rules[i]?).all (·.accepts (asset.recolor c))
    match colorConflict? rules asset with
    | none => ∃ c, rules.all (·.accepts (asset.recolor c))
    | some ids =>
      (∃ i pre, ids = pre ++ [i] ∧ pre.Sublist (List.range i) ∧ i < rules.length ∧
        ∀ n, (∃ c, (rules.take n).all (·.accepts (asset.recolor c))) ↔ n ≤ i) ∧
      ¬ feasible ids ∧ ∀ ys, ys.Sublist ids → ys.length < ids.length → feasible ys := by
  let solve := fun rs => repairColor? rs asset
  have result := Assignment.prefixConflict_spec solve rules
    (fun rs => ∃ c, rs.all (·.accepts (asset.recolor c)))
    (fun rs => repairColor?_isSome_iff rs asset) ⟨asset.content.color,rfl⟩ (recolor_sublist asset)
  unfold colorConflict?
  cases h : Assignment.prefixConflict? solve rules <;> rw [h] at result
  · exact result
  obtain ⟨⟨i,pre,blocked,eq,sub⟩,bad,smaller⟩ := result
  have bounds := Threshold.checkPrefixes_spec solve rules
    (fun rs c => rs.all (·.accepts (asset.recolor c)) = true) (by
      intro rs
      have spec := repairColor?_spec rs asset
      cases found : solve rs <;> rw [show repairColor? rs asset = _ from found] at spec
      · simpa only [Bool.not_eq_true] using spec
      · exact spec.1)
    ⟨asset.content.color,rfl⟩ (fun {_ _} valid n =>
      recolor_sublist asset (List.take_sublist n _) ⟨_,valid⟩)
  rw [blocked] at bounds
  exact ⟨⟨i,pre,eq,sub,bounds⟩,bad,smaller⟩

/-- List each original index whose removal makes the full rule list feasible.
Return none on success and some [] when no single deletion suffices. -/
def singleColorRepairs? : Option (List Nat) :=
  Assignment.singleRepairs? (fun rs => repairColor? rs asset) rules

theorem singleColorRepairs_spec :
    match singleColorRepairs? rules asset with
    | none => ∃ c, rules.all (·.accepts (asset.recolor c))
    | some ids => (¬∃ c, rules.all (·.accepts (asset.recolor c))) ∧
      ids.Sublist (List.range rules.length) ∧
      ∀ i, i ∈ ids ↔ i < rules.length ∧ ∃ c, (rules.eraseIdx i).all (·.accepts (asset.recolor c)) := by
  have result := Assignment.singleRepairs_spec (fun rs => repairColor? rs asset) rules
    (fun rs => ∃ c, rs.all (·.accepts (asset.recolor c)))
    (fun rs => repairColor?_isSome_iff rs asset) ⟨asset.content.color,rfl⟩ (recolor_sublist asset)
  unfold singleColorRepairs?
  cases h : Assignment.singleRepairs? (fun rs => repairColor? rs asset) rules <;>
    rw [h] at result <;> exact result

end Gamelib.VisualRule
