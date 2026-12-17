import Gamelib.Core.Scale
import Gamelib.Verification.Balance.Cash
import Gamelib.Verification.Balance.Growth
import Gamelib.Verification.Search

/-! Compare strategies and check reward growth and repeatable cash gains. -/

namespace Gamelib

/-- Each entry compares the same two strategies under one opposing choice. -/
def dominates {A B : Type} (score : A → B → Int) (alternatives : List B) (a b : A) :=
  alternatives.all (fun x => score b x ≤ score a x) &&
  alternatives.any (fun x => score b x < score a x)

theorem dominates_iff {A B : Type} (score : A → B → Int) (xs : List B) (a b : A) :
    dominates score xs a b = true ↔
    (∀ x ∈ xs, score b x ≤ score a x) ∧ ∃ x ∈ xs, score b x < score a x := by
  simp [dominates,List.any_eq_true]

end Gamelib
