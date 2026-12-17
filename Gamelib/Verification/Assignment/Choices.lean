import Gamelib.Verification.Assignment.Basic
import Gamelib.Verification.Assignment.Choices.Validation

/-! Relate the assignment solver's output to the proposed choices checker. -/

namespace Gamelib.Assignment

variable {A C : Type} (compatible : A × C → A × C → Bool)
variable (options : A → List C) (fits : A × C → Bool)

theorem solve_checkChoices [DecidableEq C] {items : List A} {plan : List (A × C)}
    (h : solve compatible (items.map (choices options fits)) = some plan) :
    checkChoices compatible options fits items (plan.map Prod.snd) := by
  have valid := solve_valid compatible h
  have order := ((picks_choices options fits items plan).mp valid.1).1
  rw [checkChoices_iff,← List.zip_of_prod order rfl]
  exact ⟨by rw [← order]; simp,valid⟩

end Gamelib.Assignment
