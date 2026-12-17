import Gamelib.Verification.Assignment.Optimization.Feasibility
import Gamelib.Verification.Repair.Preferences

/-! Price count preferences while enforcing required counts and the final check. -/

namespace Gamelib.Assignment

variable {A R : Type} (compatible : A → A → Bool) (rows : List (List A))
  (rule : R → CountRule A) (cost : R → Nat)

private theorem countSolver_spec (accept : List A → Bool) :
    Preference.SolverSpec (fun rs => solveCounted compatible rows (rs.map rule) accept)
      (fun r xs => (rule r).accepts xs) (fun xs => Valid compatible rows xs ∧ accept xs) := by
  intro rs
  dsimp only
  rw [solveCounted_eq]
  have spec := solveWhere_spec compatible rows
    (fun xs => ((rs.map rule).all fun r => r.accepts xs) && accept xs)
  cases h : solveWhere compatible rows
      (fun xs => ((rs.map rule).all fun r => r.accepts xs) && accept xs) <;> rw [h] at spec
  · rintro xs ⟨⟨valid,pass⟩,counts⟩
    have all : (rs.map rule).all fun r => r.accepts xs := by simpa using counts
    simpa [pass,all] using spec xs valid
  · obtain ⟨valid,ok⟩ := spec
    obtain ⟨counts,pass⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨valid,pass⟩,by simpa using counts⟩

/-- Enforce required counts and the final check. Charge each missed preference
once per occurrence, regardless of the size of the count discrepancy. -/
def repairCounts (required prefs : List R) (accept : List A → Bool := fun _ => true) :
    Option (List A × List R × Nat) :=
  let solve := fun rs : List R => solveCounted compatible rows (rs.map rule) accept
  (Preference.minimize solve cost required prefs).map fun (xs,total) =>
    (xs,Preference.missed (fun r ys => (rule r).accepts ys) prefs xs,total)

theorem repairCounts_spec (required prefs : List R) (accept : List A → Bool) :
    let valid := fun xs => (Valid compatible rows xs ∧ accept xs) ∧
      ∀ r ∈ required, (rule r).accepts xs
    let missed := Preference.missed (fun r xs => (rule r).accepts xs) prefs
    match repairCounts compatible rows rule cost required prefs accept with
    | none => ∀ xs, ¬ valid xs
    | some (xs,unmet,total) =>
      valid xs ∧ unmet = missed xs ∧ total = (unmet.map cost).sum ∧
        ∀ ys, valid ys → total ≤ ((missed ys).map cost).sum := by
  let solve := fun rs : List R => solveCounted compatible rows (rs.map rule) accept
  have spec := Preference.minimize_spec _ _ cost _
    (countSolver_spec compatible rows rule accept) required prefs
  unfold repairCounts
  dsimp only
  generalize h : Preference.minimize solve cost required prefs = result
  rw [show Preference.minimize _ cost required prefs = result from h] at spec
  cases result with
  | none => exact spec
  | some pair =>
    obtain ⟨xs,total⟩ := pair
    exact ⟨spec.1,rfl,spec.2⟩

end Gamelib.Assignment
