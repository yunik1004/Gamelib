import Gamelib.Core.Quadratic

/-! Bound the first contact time of a quadratic signed gap without extracting a square root. -/

namespace Gamelib.Quadratic
variable (q : Quadratic)

-- A positive midpoint alone cannot exclude an earlier contact and separation.
private def refineContact (lo hi : Rat) : Nat → Rat × Rat
  | 0 => (lo,hi)
  | n+1 =>
    let mid := (lo+hi)/2
    let u := q.minimumTime mid
    if q.value u ≤ 0 then refineContact lo u n else refineContact mid hi n

/-- Bracket the first time the gap reaches zero or below, including tangency.
Return `none` for a negative deadline or no contact by the deadline. An
initial contact returns `(0,0)`. Each bit halves the maximum bracket width.
The upper endpoint is a contact sample even when the boundary is irrational. -/
def contactWindow (deadline : Rat) (bits : Nat) : Option (Rat × Rat) :=
  if deadline < 0 then none
  else if q.value 0 ≤ 0 then some (0,0)
  else
    let u := q.minimumTime deadline
    if q.value u ≤ 0 then some (q.refineContact 0 u bits) else none

private theorem refine_spec (lo hi : Rat) (bits : Nat) (start : 0 ≤ lo) (finish : 0 ≤ hi)
    (clear : ∀ t : Rat, 0 ≤ t → t < lo → 0 < q.value t) (hit : q.value hi ≤ 0) :
    let result := q.refineContact lo hi bits
    lo ≤ result.1 ∧ result.1 ≤ result.2 ∧ result.2 ≤ hi ∧ q.value result.2 ≤ 0 ∧
      (∀ t : Rat, 0 ≤ t → t < result.1 → 0 < q.value t) ∧
      (result.2 - result.1) * 2^bits ≤ hi - lo := by
  induction bits generalizing lo hi with
  | zero =>
    have le : lo ≤ hi := Rat.not_lt.mp fun lt => Rat.not_lt.mpr hit (clear hi finish lt)
    exact ⟨Rat.le_refl,le,Rat.le_refl,hit,clear,by simp [refineContact]⟩
  | succ n ih =>
    have le : lo ≤ hi := Rat.not_lt.mp fun lt => Rat.not_lt.mpr hit (clear hi finish lt)
    let mid := (lo+hi)/2
    let u := q.minimumTime mid
    have between : lo ≤ mid ∧ mid ≤ hi := by unfold mid; grind
    obtain ⟨pos,upper,best⟩ := q.minimumTime_spec mid (Rat.le_trans start between.1)
    rw [refineContact]
    split
    · rename_i yes
      obtain ⟨a,b,c,d,e,width⟩ := ih lo u start pos clear yes
      refine ⟨a,b,Rat.le_trans c (Rat.le_trans upper between.2),d,e,?_⟩
      rw [Rat.pow_succ]
      change u ≤ (lo+hi)/2 at upper
      grind
    · rename_i no
      have absent : ∀ t : Rat, 0 ≤ t → t < mid → 0 < q.value t := by
        intro t ht lt
        exact Rat.not_le.mp fun h => no (Rat.le_trans (best t ht (Rat.le_of_lt lt)) h)
      obtain ⟨a,b,c,d,e,width⟩ := ih mid hi (Rat.le_trans start between.1) finish absent hit
      refine ⟨Rat.le_trans between.1 a,b,c,d,e,?_⟩
      rw [Rat.pow_succ]
      unfold mid at *
      grind

/-- The upper endpoint has nonpositive gap. Every nonnegative rational time
before the lower endpoint has positive gap. The width is at most
`deadline / 2^bits`, expressed without division. -/
theorem contactWindow_spec {deadline lo hi : Rat} {bits : Nat}
    (found : q.contactWindow deadline bits = some (lo,hi)) :
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ deadline ∧ q.value hi ≤ 0 ∧
      (∀ t : Rat, 0 ≤ t → t < lo → 0 < q.value t) ∧
      (hi-lo) * 2^bits ≤ deadline := by
  unfold contactWindow at found
  split at found
  · contradiction
  rename_i valid
  have valid := Rat.not_lt.mp valid
  split at found
  · cases found
    simp_all
    grind
  dsimp only at found
  split at found
  · rename_i hit
    obtain ⟨pos,bound,_⟩ := q.minimumTime_spec deadline valid
    have result := q.refine_spec 0 _ bits Rat.le_refl pos (by intros; grind) hit
    rw [Option.some.inj found] at result
    obtain ⟨a,b,c,d,e,width⟩ := result
    exact ⟨a,b,Rat.le_trans c bound,d,e,Rat.le_trans width (by grind)⟩
  · contradiction

theorem contactWindow_none_iff (deadline : Rat) (bits : Nat) :
    q.contactWindow deadline bits = none ↔
      ∀ t : Rat, 0 ≤ t → t ≤ deadline → 0 < q.value t := by
  by_cases neg : deadline < 0
  · simp [contactWindow,neg]; grind
  have valid := Rat.not_lt.mp neg
  obtain ⟨pos,bound,best⟩ := q.minimumTime_spec deadline valid
  simp only [contactWindow,neg,ite_false]
  constructor
  · intro none t ht le
    split at none
    · contradiction
    split at none
    · contradiction
    rename_i no
    exact Rat.not_le.mp fun h => no (Rat.le_trans (best t ht le) h)
  · intro clear
    rw [ite_eq_right (Rat.not_le.mpr (clear 0 Rat.le_refl valid)),
      ite_eq_right (Rat.not_le.mpr (clear _ pos bound))]

end Gamelib.Quadratic
