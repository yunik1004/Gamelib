import Gamelib.Core.Modifier.Endpoints
import Gamelib.Core.Tuning

/-! Check whether all attainable values stay within a tuning row's limits. -/

namespace Gamelib

private def Tuning.checkBounds {Id : Type} (p : Tuning) (b : Option (Modifier.Bounds Id)) : Bool :=
  p.valid && match b with
  | none => false
  | some r => p.minimum ≤ r.low.value && r.high.value ≤ p.maximum

private theorem Tuning.checkBounds_iff {Id : Type} (p : Tuning) (b : Option (Modifier.Bounds Id))
    (rs : List (Modifier.Result Id))
    (spec : match b with | none => rs = [] | some pair => pair.Exact rs) :
    p.checkBounds b ↔ p.valid ∧ rs ≠ [] ∧
      ∀ r ∈ rs, p.minimum ≤ r.value ∧ r.value ≤ p.maximum := by
  cases b with
  | none =>
    change rs = [] at spec
    simp [checkBounds,spec]
  | some pair =>
    have nonempty : rs ≠ [] := fun eq => by
      have m := spec.1
      rw [eq] at m
      contradiction
    simp only [checkBounds,Bool.and_eq_true,decide_eq_true_eq]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨lo,hi⟩
      refine ⟨nonempty,?_⟩
      intro r m
      obtain ⟨a,c⟩ := spec.2.2 r m
      exact ⟨Rat.le_trans lo a,Rat.le_trans c hi⟩
    exact fun all => ⟨(all.2 _ spec.1).1,(all.2 _ spec.2.1).2⟩

/-- Require a valid base, a choice at every stage and all final values inside the tuning range. -/
def Tuning.validWith {Id : Type} (p : Tuning) (stages : List (Modifier.Stage Id)) : Bool :=
  p.checkBounds (Modifier.bounds p.initial stages)

theorem Tuning.validWith_iff {Id : Type} (p : Tuning) (stages : List (Modifier.Stage Id)) :
    p.validWith stages ↔ p.valid ∧ [] ∉ stages ∧
      ∀ r ∈ Modifier.outcomes p.initial stages, p.minimum ≤ r.value ∧ r.value ≤ p.maximum := by
  rw [validWith,checkBounds_iff _ _ _ (Modifier.bounds_spec ..),ne_eq,Modifier.outcomes_empty]

/-- Require a valid base, at least one permitted path and all permitted final values in range. -/
def Tuning.validUnder {S Id : Type} [DecidableEq S] [Hashable S] (p : Tuning)
    (policy : Modifier.Policy S Id) (stages : List (Modifier.Stage Id)) : Bool :=
  p.checkBounds (policy.bounds p.initial stages)

theorem Tuning.validUnder_iff {S Id : Type} [DecidableEq S] [Hashable S] (p : Tuning)
    (policy : Modifier.Policy S Id) (stages : List (Modifier.Stage Id)) :
    p.validUnder policy stages ↔ p.valid ∧ policy.outcomes p.initial stages ≠ [] ∧
      ∀ r ∈ policy.outcomes p.initial stages, p.minimum ≤ r.value ∧ r.value ≤ p.maximum :=
  p.checkBounds_iff _ _ (policy.bounds_spec ..)

end Gamelib
