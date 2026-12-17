import Gamelib.Interaction.TapPlan.Spaced
import Gamelib.Verification.Assignment.Prefix

/-! Isolate spacing conflicts and identify single-row repairs in a full chart. -/

namespace Gamelib.InputCue

variable {K : Type} [DecidableEq K] (gap : K → Nat)

omit [DecidableEq K] in
private theorem spacedFeasible_sublist {rows subrows : List (InputCue K)}
    (sub : subrows.Sublist rows) (ok : ∃ xs, Fits rows xs ∧ Spaced gap xs) :
    ∃ xs, Fits subrows xs ∧ Spaced gap xs := by
  obtain ⟨xs,fit⟩ := ok
  obtain ⟨ys,part,valid⟩ := fit.1.sublist sub
  exact ⟨ys,valid,List.Pairwise.sublist part fit.2⟩

/-- Isolate a failing subsequence of the first unplayable prefix. The result
lists original row indices in increasing order, ending at the blocking row. -/
def spacedConflict? (cs : List (InputCue K)) : Option (List Nat) :=
  Assignment.prefixConflict? (planSpaced gap) cs

theorem spacedConflict_spec (cs : List (InputCue K)) :
    let playable := fun ids : List Nat =>
      ∃ xs, Fits (ids.filterMap fun j => cs[j]?) xs ∧ Spaced gap xs
    match spacedConflict? gap cs with
    | none => ∃ xs, Fits cs xs ∧ Spaced gap xs
    | some ids =>
      (∃ i pre, planSpacedChecked gap cs = .error i ∧ ids = pre ++ [i] ∧
        pre.Sublist (List.range i)) ∧
      ¬ playable ids ∧ ∀ ys, ys.Sublist ids → ys.length < ids.length → playable ys := by
  have result := Assignment.prefixConflict_spec (planSpaced gap) cs
    (fun rows => ∃ xs, Fits rows xs ∧ Spaced gap xs) (planSpaced_iff gap)
    ⟨[],by simp [Fits,Matches,Spaced]⟩ (spacedFeasible_sublist gap)
  unfold spacedConflict?
  cases h : Assignment.prefixConflict? (planSpaced gap) cs <;> rw [h] at result <;> exact result

/-- For an unplayable chart, list every single row whose removal allows
a full plan. Return none if the original chart is already playable. -/
def spacedRepairs? (cs : List (InputCue K)) : Option (List Nat) :=
  Assignment.singleRepairs? (planSpaced gap) cs

theorem spacedRepairs_spec (cs : List (InputCue K)) :
    match spacedRepairs? gap cs with
    | none => ∃ xs, Fits cs xs ∧ Spaced gap xs
    | some ids => (¬∃ xs, Fits cs xs ∧ Spaced gap xs) ∧ ids.Sublist (List.range cs.length) ∧
        ∀ i, i ∈ ids ↔ i < cs.length ∧ ∃ xs, Fits (cs.eraseIdx i) xs ∧ Spaced gap xs := by
  have result := Assignment.singleRepairs_spec (planSpaced gap) cs
    (fun rows => ∃ xs, Fits rows xs ∧ Spaced gap xs) (planSpaced_iff gap)
    ⟨[],by simp [Fits,Matches,Spaced]⟩ (spacedFeasible_sublist gap)
  unfold spacedRepairs?
  cases h : Assignment.singleRepairs? (planSpaced gap) cs <;> rw [h] at result <;> exact result

end Gamelib.InputCue
