import Gamelib.Time.BookingScan
import Gamelib.Verification.Assignment.Basic

/-! Test the first eligible choice of every booking before backtracking.
The fast path preserves both the chosen plan and the order of conflict trials. -/

namespace Gamelib.BookingSearch

open Assignment
variable {I T C : Type}
  (clear : Booking I T × C → Booking I T × C → Bool)

private theorem heads_exist {A : Type} {rows : List (List A)}
    (ok : rows.any List.isEmpty = false) : (rows.mapM List.head?).isSome := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases row with
    | nil => simp at ok
    | cons x row =>
      simp at ok
      obtain ⟨xs,h⟩ := Option.isSome_iff_exists.mp (ih (by simpa using ok))
      simp [h]

private def run (rows : List (List (Booking I T × C)))
    (bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  match rows.mapM List.head? with
  | none => none
  | some ps =>
    if BookingScan.separated clear ps bound then some ps else solve clear rows

private theorem run_eq (bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b)
    (rows : List (List (Booking I T × C))) :
    run clear rows bound = solve clear rows := by
  unfold run
  cases h : rows.mapM List.head? with
  | none =>
    symm
    apply (solve_none_iff ..).mpr
    intro ps valid
    have ok := heads_exist (valid_nonempty clear valid)
    simp [h] at ok
  | some ps =>
    dsimp only
    split
    · rename_i ok
      exact (solve_of_heads clear h ((BookingScan.separated_iff ..).mp ok)).symm
    · rfl

variable (choices : Booking I T → List (Booking I T × C)) (items : List (Booking I T))

/-- Select a plan in option order. Compiled search tries the row heads together first. -/
def place (_bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  solve clear (items.map choices)

/-- Return the same plan or conflict as the ordinary assignment search. -/
def placeOrConflict (_bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  solveOrConflict clear choices items

/-- Isolate a failing sublist using the same prepared choices throughout. -/
def conflict (_bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  Assignment.conflict clear choices items

private def placeFast (bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  run clear (items.map choices) bound

private def combinedFast (bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  Assignment.Internal.preparedSearchWith choices (fun rows => run clear rows bound) items

private def conflictFast (bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  match combinedFast clear choices items bound with
  | .ok _ => none
  | .error core => some core

@[csimp] private theorem place_fast : @place = @placeFast := by
  funext I T C clear choices items bound
  exact (run_eq clear bound _).symm

@[csimp] private theorem combined_fast : @placeOrConflict = @combinedFast := by
  funext I T C clear choices items bound
  exact (Assignment.Internal.preparedSearchWith_eq clear choices _ (run_eq clear bound) items).symm

@[csimp] private theorem conflict_fast : @conflict = @conflictFast := by
  funext I T C clear choices items bound
  unfold conflictFast
  rw [← combined_fast,placeOrConflict]
  refine solveOrConflict_elim clear choices items ?_ ?_ <;> exact fun _ _ hit => hit

end Gamelib.BookingSearch
