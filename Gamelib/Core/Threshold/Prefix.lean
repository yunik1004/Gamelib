import Gamelib.Core.Threshold.Basic

/-! Locate the first row that makes a sequence infeasible. -/

namespace Gamelib.Threshold

variable {A B : Type} (solve : List A → Option B) (rows : List A)

/-- Return the full solution or the zero-based index of the first row that
makes a prefix fail. The solver must accept the empty list and preserve
success on shorter prefixes. Only failures trigger a binary search. -/
def checkPrefixes : Except Nat B :=
  match solve rows with
  | some result => .ok result
  | none => .error (least (fun i => (solve (rows.take (i+1))).isNone) (rows.length-1))

theorem checkPrefixes_toOption : (checkPrefixes solve rows).toOption = solve rows := by
  unfold checkPrefixes
  cases solve rows <;> rfl

theorem checkPrefixes_spec (P : List A → B → Prop)
    (check : ∀ xs, match solve xs with
      | some result => P xs result
      | none => ∀ result, ¬P xs result)
    (empty : ∃ result, P [] result)
    (down : ∀ {xs result}, P xs result → ∀ n, ∃ other, P (xs.take n) other) :
    match checkPrefixes solve rows with
    | .ok result => P rows result
    | .error i => i < rows.length ∧ ∀ n, (∃ result, P (rows.take n) result) ↔ n ≤ i := by
  unfold checkPrefixes
  have full := check rows
  cases h : solve rows <;> rw [h] at full
  case some => exact full
  let possible := fun n => ∃ result, P (rows.take n) result
  have zero : possible 0 := by simpa [possible] using empty
  have shorter {a b : Nat} (le : a ≤ b) (ok : possible b) : possible a := by
    obtain ⟨_,fit⟩ := ok
    simpa [possible,List.take_take,Nat.min_eq_left le] using down fit a
  have fail : ¬possible rows.length := by simpa [possible] using full
  have pos : 0 < rows.length := Nat.pos_of_ne_zero (fun e => fail (e.symm ▸ zero))
  have bound : ¬possible (rows.length-1+1) := by rwa [Nat.sub_add_cancel pos]
  let test := fun i => (solve (rows.take (i+1))).isNone
  have correct (i) : test i ↔ ¬possible (i+1) := by
    have spec := check (rows.take (i+1))
    unfold test possible
    cases eq : solve (rows.take (i+1)) <;> rw [eq] at spec
    · simpa using spec
    · exact iff_of_false (by simp) (fun bad => bad ⟨_,spec⟩)
  have spec := least_spec test (fun i => ¬possible (i+1)) correct
    (fun bad le ok => bad (shorter (Nat.succ_le_succ le) ok)) _ bound
  let i := least test (rows.length-1)
  refine ⟨Nat.lt_of_le_of_lt (spec.2 _ bound) (by omega),fun n => ?_⟩
  change possible n ↔ n ≤ i
  constructor
  · exact fun ok => Nat.le_of_not_gt (fun gt => spec.1 (shorter gt ok))
  · intro le
    cases n with
    | zero => exact zero
    | succ k =>
      apply Classical.byContradiction
      intro bad
      exact (Nat.not_lt_of_ge (spec.2 k bad)) le

end Gamelib.Threshold
