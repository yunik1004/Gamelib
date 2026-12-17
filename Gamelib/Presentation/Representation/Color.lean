import Gamelib.Presentation.Representation.Basic
import Gamelib.Presentation.RGB

/-! Repair an asset's RGB color while keeping its identity, geometry and material. -/

namespace Gamelib
variable {I G M : Type}

/-- Change only the declared color of a visual asset. -/
def Asset.recolor {C : Type} (asset : Asset I (Visual G M C)) (color : C) :=
  { asset with content := { asset.content with color } }

namespace VisualRule

-- Any solution must occur in the first exact color or palette.
private def candidates : List (VisualRule I G M RGB) → List RGB
  | [] => []
  | .color c :: _ => [c]
  | .palette cs :: _ => cs
  | _ :: rest => candidates rest

variable [DecidableEq I] [DecidableEq G] [DecidableEq M]
  (rules : List (VisualRule I G M RGB)) (asset : Asset I (Visual G M RGB))

private theorem mem_candidates {c : RGB}
    (bad : rules.all (·.accepts asset) = false)
    (ok : rules.all (·.accepts (asset.recolor c)) = true) :
    c ∈ candidates rules := by
  induction rules with
  | nil => contradiction
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    rw [List.all_cons] at bad
    cases r with
    | color x => simpa [accepts,Asset.recolor,candidates] using head
    | palette xs => simpa [accepts,Asset.recolor,candidates] using head
    | _ =>
      apply ih _ tail
      simp only [accepts,Asset.recolor] at head bad ⊢
      simpa only [head,Bool.true_and] using bad

/-- Keep a compliant color. Otherwise choose the closest RGB code satisfying
every rule. Equal distances favor the first occurrence in the first color
constraint. Return none if no color alone can satisfy the rules. -/
def repairColor? : Option RGB :=
  if rules.all (·.accepts asset) then some asset.content.color
  else asset.content.color.nearest? ((candidates rules).filter fun c =>
    rules.all (·.accepts (asset.recolor c)))

/-- The optimum ranges over all RGB codes, even when no palette was supplied. -/
theorem repairColor?_spec :
    match repairColor? rules asset with
    | none => ∀ c, rules.all (·.accepts (asset.recolor c)) = false
    | some c => rules.all (·.accepts (asset.recolor c)) = true ∧
        ∀ d, rules.all (·.accepts (asset.recolor d)) = true →
          asset.content.color.distanceSq c ≤ asset.content.color.distanceSq d := by
  unfold repairColor?
  cases h : rules.all (·.accepts asset) with
  | true =>
    have zero := (RGB.distanceSq_eq_zero asset.content.color asset.content.color).mpr rfl
    exact ⟨h,fun _ _ => by rw [zero]; exact Nat.zero_le _⟩
  | false =>
    let cs := (candidates rules).filter fun c => rules.all (·.accepts (asset.recolor c))
    have mem (d : RGB) (ok : rules.all (·.accepts (asset.recolor d)) = true) : d ∈ cs :=
      List.mem_filter.mpr ⟨mem_candidates rules asset h ok,ok⟩
    have spec := asset.content.color.nearest?_spec cs
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [cs] at spec
    split <;> rename_i hit <;> rw [hit] at spec
    · intro c
      cases valid : rules.all (·.accepts (asset.recolor c)) with
      | false => rfl
      | true => simpa [show cs = [] from spec] using mem c valid
    · exact ⟨(List.mem_filter.mp spec.1).2,fun d ok => spec.2 d (mem d ok)⟩

theorem repairColor?_eq_none_iff :
    repairColor? rules asset = none ↔
      ∀ c, rules.all (·.accepts (asset.recolor c)) = false := by
  have spec := repairColor?_spec rules asset
  cases hit : repairColor? rules asset <;> rw [hit] at spec
  · exact iff_of_true rfl spec
  · exact iff_of_false (by simp) fun impossible => Bool.noConfusion
      ((impossible _).symm.trans spec.1)

theorem repairColor?_eq_self_iff :
    repairColor? rules asset = some asset.content.color ↔ rules.all (·.accepts asset) := by
  constructor
  · intro h
    have spec := repairColor?_spec rules asset
    rw [h] at spec
    exact spec.1
  · intro h
    simp [repairColor?,h]

/-- A second repair keeps the chosen color. -/
theorem repairColor?_stable {c : RGB} (ok : repairColor? rules asset = some c) :
    repairColor? rules (asset.recolor c) = some c := by
  have spec := repairColor?_spec rules asset
  rw [ok] at spec
  exact (repairColor?_eq_self_iff rules (asset.recolor c)).mpr spec.1

end VisualRule
end Gamelib
