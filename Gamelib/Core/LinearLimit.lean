import Gamelib.Core.Foundation.Types

namespace Gamelib

/-- One inequality on a shared rational parameter. -/
structure LinearLimit (Id : Type) where
  id : Id
  coefficient : Rat
  cap : Rat
  deriving Repr, DecidableEq

namespace LinearLimit
variable {Id : Type} (base : Interval Rat) (r : LinearLimit Id)

def Holds (x : Rat) := r.coefficient * x ≤ r.cap

private def low :=
  if r.coefficient < 0 then max base.first (-r.cap / -r.coefficient) else base.first

private def high :=
  if 0 < r.coefficient then min base.last (r.cap / r.coefficient)
  else if r.coefficient = 0 ∧ r.cap < 0 then base.first - 1 else base.last

private theorem bounds (x : Rat) :
    low base r ≤ x ∧ x ≤ high base r ↔ base.contains x ∧ r.Holds x := by
  unfold low high Interval.contains Holds
  by_cases pos : 0 < r.coefficient
  · have h := Rat.div_lt_iff (a := r.cap) (c := x) pos
    rw [Rat.mul_comm x] at h
    grind
  by_cases neg : r.coefficient < 0
  · have h := Rat.lt_div_iff (a := x) (b := -r.cap) (show 0 < -r.coefficient by grind)
    rw [Rat.mul_neg,Rat.mul_comm x] at h
    grind
  have eq : r.coefficient = 0 := by grind
  rw [eq,Rat.zero_mul]
  grind

variable (rows : List (LinearLimit Id))

/-- Return the entire feasible interval or two incompatible input rows.
A row that fails alone can occur on both sides of the conflict. -/
def solve : Except (LinearLimit Id × LinearLimit Id) (Interval Rat) :=
  if h : rows = [] then .ok base else
    let a := rows.maxOn (low base) h
    let b := rows.minOn (high base) h
    if ok : low base a ≤ high base b then .ok ⟨low base a,high base b,ok⟩
    else .error (a,b)

theorem solve_spec :
    match solve base rows with
    | .ok range => ∀ x, range.contains x ↔ base.contains x ∧ ∀ r ∈ rows, r.Holds x
    | .error (a,b) => a ∈ rows ∧ b ∈ rows ∧
        ∀ x, base.contains x → ¬(a.Holds x ∧ b.Holds x) := by
  unfold solve
  by_cases h : rows = []
  · simp [h]
  · rw [dite_eq_right h]
    let a := rows.maxOn (low base) h
    let b := rows.minOn (high base) h
    have ma : a ∈ rows := List.maxOn_mem ..
    have mb : b ∈ rows := List.minOn_mem ..
    dsimp only
    by_cases good : low base a ≤ high base b
    · rw [dite_eq_left good]
      intro x
      change low base a ≤ x ∧ x ≤ high base b ↔ _
      constructor
      · intro hx
        have all (r) (m : r ∈ rows) := (bounds base r x).mp
          ⟨Rat.le_trans (List.le_apply_maxOn_of_mem m) hx.1,
           Rat.le_trans hx.2 (List.apply_minOn_le_of_mem m)⟩
        exact ⟨(all a ma).1,fun r m => (all r m).2⟩
      · rintro ⟨inside,ok⟩
        exact ⟨((bounds base a x).mpr ⟨inside,ok a ma⟩).1,
          ((bounds base b x).mpr ⟨inside,ok b mb⟩).2⟩
    · rw [dite_eq_right good]
      refine ⟨ma,mb,?_⟩
      rintro x inside ⟨left,right⟩
      exact good (Rat.le_trans ((bounds base a x).mpr ⟨inside,left⟩).1
        ((bounds base b x).mpr ⟨inside,right⟩).2)

end LinearLimit
end Gamelib
