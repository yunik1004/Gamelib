import Gamelib.Physics.RotationSearch.Bounds

/-! Search for contact over a frame with rational witnesses and conservative
separation tests. The search samples the endpoints and subdivides the interior. -/

namespace Gamelib.Motion.RotationSearch

open Internal

/-- A hit supplies one contact fraction, which need not be the first.
An unresolved interval is the first leaf whose bounds could not rule out
contact. Other unresolved intervals may follow. -/
inductive Result where
  | clear
  | hit (fraction : Rat)
  | unresolved (lo hi : Rat)
  deriving Repr, DecidableEq

variable {I J : Type} (left right : RigidSweep) (a : Sphere I) (b : Sphere J)

private def touches (t : Rat) := a.touches b (left.atTime t) (right.atTime t)

private def visit (lo hi : Rat) (depth : Nat) : Result :=
    if apart left right a b ⟨lo,hi⟩ then .clear else
    let mid := (lo+hi)/2
    if touches left right a b mid then .hit mid else
    match depth with
    | 0 => .unresolved lo hi
    | n+1 =>
      match visit lo mid n with
      | .hit t => .hit t
      | .clear => visit mid hi n
      | .unresolved x y =>
        match visit mid hi n with
        | .hit t => .hit t
        | _ => .unresolved x y
termination_by depth

private def Evidence (lo hi : Rat) : Result → Prop
  | .clear => ∀ t, lo ≤ t → t ≤ hi → 0 < t → t < 1 → touches left right a b t = false
  | .hit t => 0 < t ∧ t < 1 ∧ touches left right a b t
  | .unresolved x y => lo ≤ x ∧ x < y ∧ y ≤ hi ∧
      ∀ t, lo ≤ t → t < x → 0 < t → t < 1 → touches left right a b t = false

private theorem visit_spec (lo hi : Rat) (depth : Nat)
    (start : 0 ≤ lo) (stop : hi ≤ 1) (order : lo < hi) :
    Evidence left right a b lo hi (visit left right a b lo hi depth) := by
  rw [visit]
  split
  · rename_i ok
    exact fun _ lower upper pos lt => apart_sound left right a b ⟨lower,upper⟩ pos lt ok
  let mid := (lo+hi)/2
  have first : lo < mid := by unfold mid; grind
  have last : mid < hi := by unfold mid; grind
  dsimp only
  split
  · exact ⟨show 0 < mid by grind,show mid < 1 by grind,by assumption⟩
  cases depth with
  | zero =>
    exact ⟨Rat.le_refl,order,Rat.le_refl,fun _ h lt => absurd h (Rat.not_le.mpr lt)⟩
  | succ n =>
    have l := visit_spec lo mid n start (by grind) first
    have r := visit_spec mid hi n (by grind) stop last
    dsimp only
    unfold mid at l r
    generalize visit left right a b lo ((lo+hi)/2) n = u at l ⊢
    generalize visit left right a b ((lo+hi)/2) hi n = v at r ⊢
    cases u <;> cases v <;> simp only [Evidence] at * <;> grind
termination_by depth

/-- Search one pair of moving spheres. Increasing the depth can resolve a
narrow pass. Tangencies at non-dyadic times may remain unresolved. -/
def search (depth : Nat) : Result :=
  if touches left right a b 0 then .hit 0 else
  if touches left right a b 1 then .hit 1 else
  visit left right a b 0 1 depth

/-- A clear result rules out contact at every rational fraction, including
unsampled times. A hit is an exact witness. Before the first unresolved
interval the entire frame prefix is clear. -/
theorem search_spec (depth : Nat) :
    match search left right a b depth with
    | .clear => ∀ t, 0 ≤ t → t ≤ 1 →
        a.touches b (left.atTime t) (right.atTime t) = false
    | .hit t => 0 ≤ t ∧ t ≤ 1 ∧ a.touches b (left.atTime t) (right.atTime t)
    | .unresolved x y => 0 ≤ x ∧ x < y ∧ y ≤ 1 ∧
        ∀ t, 0 ≤ t → t < x → a.touches b (left.atTime t) (right.atTime t) = false := by
  have h := visit_spec left right a b 0 1 depth Rat.le_refl Rat.le_refl (by decide +kernel)
  unfold search
  by_cases start : touches left right a b 0
  · rw [ite_eq_left start]
    exact ⟨Rat.le_refl,by decide +kernel,start⟩
  rw [ite_eq_right start]
  by_cases stop : touches left right a b 1
  · rw [ite_eq_left stop]
    exact ⟨by decide +kernel,Rat.le_refl,stop⟩
  rw [ite_eq_right stop]
  cases v : visit left right a b 0 1 depth <;> rw [v] at h <;> simp only [Evidence] at h <;>
    simp only [touches] at * <;> grind

end Gamelib.Motion.RotationSearch
