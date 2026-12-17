/-! Combine first matches and check inclusive or exclusive time bounds. -/

namespace Gamelib.Capacity

/-- The first tick satisfying a predicate, or no finite witness. -/
def FirstAt (P : Nat → Prop) : Option Nat → Prop
  | none => ∀ d, ¬P d
  | some d => P d ∧ ∀ k < d, ¬P k

theorem FirstAt.congr {P Q : Nat → Prop} {r : Option Nat} (h : FirstAt P r)
    (eq : ∀ d, P d ↔ Q d) : FirstAt Q r := by
  rwa [show Q = P from funext fun d => propext (eq d).symm]

/-- A predicate has a unique first-match result, including absence. -/
theorem FirstAt.unique {P : Nat → Prop} {a b : Option Nat}
    (ha : FirstAt P a) (hb : FirstAt P b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (ha _ hb.1)
  · exact False.elim (hb _ ha.1)
  · exact congrArg some (Nat.le_antisymm
      (Nat.le_of_not_lt fun lt => ha.2 _ lt hb.1)
      (Nat.le_of_not_lt fun lt => hb.2 _ lt ha.1))

/-- Test whether the predicate has ever held by an inclusive deadline. -/
theorem FirstAt.by_deadline {P : Nat → Prop} {r : Option Nat} (h : FirstAt P r) (bound : Nat) :
    r.any (· ≤ bound) ↔ ∃ d ≤ bound, P d := by
  cases r with
  | none =>
    constructor
    · simp
    · rintro ⟨d,_,hit⟩
      exact False.elim (h d hit)
  | some n =>
    simp only [Option.any_some,decide_eq_true_eq]
    constructor
    · exact fun le => ⟨n,le,h.1⟩
    · rintro ⟨d,le,hit⟩
      exact Nat.le_trans (Nat.le_of_not_lt fun lt => h.2 d lt hit) le

/-- Check all ticks strictly before the stop. A stop of zero excludes every tick. -/
theorem FirstAt.before {P : Nat → Prop} {r : Option Nat} (h : FirstAt P r) (stop : Nat) :
    r.any (· < stop) ↔ ∃ t < stop, P t := by
  cases stop with
  | zero => cases r <;> simp
  | succ bound => simpa [Nat.lt_succ_iff] using h.by_deadline bound

/-- The earlier of two first matches is the first tick satisfying either predicate.
A missing match contributes no candidate. -/
theorem FirstAt.merge {P Q : Nat → Prop} {a b : Option Nat}
    (left : FirstAt P a) (right : FirstAt Q b) :
    FirstAt (fun t => P t ∨ Q t) (Option.merge min a b) := by
  cases a <;> cases b
  · exact fun t => not_or.mpr ⟨left t,right t⟩
  · exact ⟨.inr right.1,fun t lt => not_or.mpr ⟨left t,right.2 t lt⟩⟩
  · exact ⟨.inl left.1,fun t lt => not_or.mpr ⟨left.2 t lt,right t⟩⟩
  · rename_i x y
    change FirstAt _ (some (min x y))
    refine ⟨?_,fun t lt => not_or.mpr ⟨left.2 t (by omega),right.2 t (by omega)⟩⟩
    by_cases le : x ≤ y
    · rw [Nat.min_eq_left le]
      exact .inl left.1
    rw [Nat.min_eq_right (by omega)]
    exact .inr right.1

end Gamelib.Capacity
