import Gamelib.Core.Threshold.Witness

/-! Exact extrema and deadline checks for a quadratic on a rational time interval. -/

namespace Gamelib

/-- Coefficients of `a*t*t + b*t + c`. Linear and constant functions are allowed. -/
structure Quadratic where
  a : Rat
  b : Rat
  c : Rat
  deriving DecidableEq, Repr

namespace Quadratic
variable (q : Quadratic)

def value (t : Rat) := q.a*t*t + q.b*t + q.c

/-- Minimize on the closed interval from zero to a nonnegative stop.
For a concave curve compare the endpoints, choosing zero on a tie. -/
def minimumTime (stop : Rat) : Rat :=
  if q.a ≤ 0 then
    if 0 ≤ q.a*stop + q.b then 0 else stop
  else if 0 ≤ q.b then 0
  else if 2*q.a*stop + q.b ≤ 0 then stop
  else -q.b / (2*q.a)

private theorem square (x : Rat) : 0 ≤ x*x := by
  rcases (show 0 ≤ x ∨ x ≤ 0 from Rat.le_total) with h|h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem minimumTime_spec (stop : Rat) (valid : 0 ≤ stop) :
    let u := q.minimumTime stop
    0 ≤ u ∧ u ≤ stop ∧ ∀ t : Rat, 0 ≤ t → t ≤ stop → q.value u ≤ q.value t := by
  simp only [minimumTime,value]
  split
  · rename_i neg
    split
    · rename_i up
      refine ⟨Rat.le_refl,valid,fun t lo hi => ?_⟩
      have := Rat.mul_nonneg (show 0 ≤ -q.a by grind)
        (Rat.mul_nonneg lo (show 0 ≤ stop-t by grind))
      have := Rat.mul_nonneg up lo
      grind
    · rename_i down
      refine ⟨valid,Rat.le_refl,fun t lo hi => ?_⟩
      have := Rat.mul_nonneg (show 0 ≤ -q.a by grind)
        (Rat.mul_nonneg lo (show 0 ≤ stop-t by grind))
      have := Rat.mul_nonneg (show 0 ≤ -(q.a*stop+q.b) by grind) (show 0 ≤ stop-t by grind)
      grind
  have pos : 0 < q.a := by grind
  split
  · rename_i up
    refine ⟨Rat.le_refl,valid,fun t lo hi => ?_⟩
    have := Rat.mul_nonneg (Rat.le_of_lt pos) (square t)
    have := Rat.mul_nonneg up lo
    grind
  split
  · rename_i down
    refine ⟨valid,Rat.le_refl,fun t lo hi => ?_⟩
    have := Rat.mul_nonneg (Rat.le_of_lt pos) (square (t-stop))
    have := Rat.mul_nonneg (show 0 ≤ -(2*q.a*stop+q.b) by grind) (show 0 ≤ stop-t by grind)
    grind
  have den : 0 < 2*q.a := by grind
  have lo : 0 < -q.b/(2*q.a) := by rw [Rat.lt_div_iff den,Rat.zero_mul]; grind
  have hi : -q.b/(2*q.a) < stop := by rw [Rat.div_lt_iff den]; grind
  refine ⟨Rat.le_of_lt lo,Rat.le_of_lt hi,fun t _ _ => ?_⟩
  suffices aux : ∀ u : Rat, u*(2*q.a) = -q.b →
      q.a*u*u+q.b*u+q.c ≤ q.a*t*t+q.b*t+q.c from
    aux _ (Rat.div_mul_cancel (Rat.ne_of_gt den))
  intro u eq
  have := Rat.mul_nonneg (Rat.le_of_lt pos) (square (t-u))
  rw [show q.b = -(u*(2*q.a)) by grind]
  grind

private def witness (n : Nat) : Option Rat :=
  let u := q.minimumTime n
  if q.value u ≤ 0 then some u else none

/-- First integer deadline by which the value has reached zero or below.
The rational witness minimizes the value through that deadline and may
come after the first crossing. The cap includes both zero and its final tick. -/
def firstNonpositive (cap : Nat) := Threshold.findWith? q.witness cap

theorem firstNonpositive_spec (cap : Nat) :
    let hit := fun (n : Nat) (t : Rat) => 0 ≤ t ∧ t ≤ n ∧ q.value t ≤ 0
    match q.firstNonpositive cap with
    | none => ∀ n, n ≤ cap → ¬ ∃ t, hit n t
    | some (n,t) => hit n t ∧ n ≤ cap ∧ ∀ k, (∃ s, hit k s) → n ≤ k := by
  let hit := fun (n : Nat) (t : Rat) => 0 ≤ t ∧ t ≤ n ∧ q.value t ≤ 0
  have spec := Threshold.findWith_valid q.witness cap hit (by
    intro n
    obtain ⟨lo,hi,best⟩ := q.minimumTime_spec n Rat.natCast_nonneg
    unfold witness
    dsimp only
    by_cases ok : q.value (q.minimumTime n) ≤ 0
    · rw [ite_eq_left ok]
      exact ⟨lo,hi,ok⟩
    · rw [ite_eq_right ok]
      exact fun t ⟨l,h,yes⟩ => ok (Rat.le_trans (best t l h) yes))
    (fun ⟨l,h,yes⟩ le => ⟨l,Rat.le_trans h (Rat.natCast_le_natCast.mpr le),yes⟩)
  unfold firstNonpositive
  cases e : Threshold.findWith? q.witness cap with
  | none => rw [e] at spec; exact spec
  | some pair => cases pair; rw [e] at spec; exact spec

end Quadratic
end Gamelib
