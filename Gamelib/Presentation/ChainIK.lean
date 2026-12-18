import Gamelib.Presentation.MotionChain
import Gamelib.Core.Minimum
import Gamelib.Core.Memo

/-! Search a chain from the tip back toward the root using rational rotations. -/

namespace Gamelib.Animation.MotionChain

variable {B : Type} [DecidableEq B]

/-- Six local turns about the coordinate axes. The step is the tangent of
half the turn angle, so one gives quarter turns. -/
def turns (step : Rat) : List Rotation3 :=
  [⟨1,step,0,0⟩,⟨1,-step,0,0⟩,⟨1,0,step,0⟩,⟨1,0,-step,0⟩,
    ⟨1,0,0,step⟩,⟨1,0,0,-step⟩].filterMap Rotation3.ofQuaternion

variable (chain : List (Link B)) (root : Rigid3) (target : Vector3)

def tipError (pose : B → Rotation3) := ((tip chain root pose).position - target).normSq

@[noinline] private def improve (step : Rat) (state : Memoized B Rotation3) (link : Link B) :
    Memoized B Rotation3 :=
  let pose := state.run
  let current := pose link.bone
  let update := fun r j => if j = link.bone then r else pose j
  let candidates := ((turns step).map current.compose).filter fun r =>
    chain.all fun l => l.bone != link.bone || l.allows r
  let best := ((current :: candidates).minOn? fun r => tipError chain root target (update r)).getD current
  ⟨update best⟩

private theorem improve_le (step : Rat) (pose : B → Rotation3) (link : Link B) :
    tipError chain root target (improve chain root target step ⟨pose⟩ link).run ≤
      tipError chain root target pose := by
  let current := pose link.bone
  let update := fun r j => if j = link.bone then r else pose j
  have same : update current = pose := by
    funext j
    simp [update,current]
    intro h; rw [h]
  let candidates := ((turns step).map current.compose).filter fun r =>
    chain.all fun l => l.bone != link.bone || l.allows r
  let score := fun r => tipError chain root target (update r)
  have spec := minOn?_spec score (current :: candidates)
  change score (((current :: candidates).minOn? score).getD current) ≤ _
  cases hit : (current :: candidates).minOn? score with
  | none => exact (by simpa only [score,same,Option.getD_none] using (Rat.le_refl (a := tipError chain root target pose)))
  | some r =>
    rw [hit] at spec
    have le := spec.2 current (by simp)
    simpa only [score,same,Option.getD_some] using le

/-- Refine a seed in the supplied step order. At each joint keep the current
rotation on a tie. Only the changed bone can acquire a new rotation.
A repeated bone ID denotes one shared rotation. -/
@[noinline] def refinePose (seed : B → Rotation3) (steps : List Rat) : Memoized B Rotation3 :=
  steps.foldl (fun pose s => chain.reverse.foldl (improve chain root target s) pose) ⟨seed⟩

/-- Additional turns cannot increase the squared tip error. -/
theorem refinePose_le (seed : B → Rotation3) (steps : List Rat) :
    tipError chain root target (refinePose chain root target seed steps).run ≤
      tipError chain root target seed := by
  have pass (s : Rat) (links : List (Link B)) (pose : B → Rotation3) :
      tipError chain root target (links.foldl (improve chain root target s) ⟨pose⟩).run ≤
        tipError chain root target pose := by
    induction links generalizing pose with
    | nil => exact Rat.le_refl
    | cons l ls ih => exact Rat.le_trans (ih (improve chain root target s ⟨pose⟩ l).run) (improve_le _ _ _ _ _ _)
  induction steps generalizing seed with
  | nil => exact Rat.le_refl
  | cons s ss ih =>
    exact Rat.le_trans (ih (chain.reverse.foldl (improve chain root target s) ⟨seed⟩).run) (pass _ _ _)

/-- Start at the bind pose and halve the step after each pass. Return only
a pose meeting every swing limit and the requested squared tolerance.
A miss can be a local minimum. -/
def autoSolve? (toleranceSq : Rat) (passes : Nat) : Option (B → Rotation3) :=
  let pose := refinePose chain root target (fun _ => .identity)
    ((List.range passes).map fun i => 1 / (2 : Rat)^i)
  solve? chain root target toleranceSq id [pose.run]

theorem autoSolve?_spec {toleranceSq : Rat} {passes : Nat} {pose : B → Rotation3}
    (hit : autoSolve? chain root target toleranceSq passes = some pose) :
    (∀ l ∈ chain, l.allows (pose l.bone)) ∧ tipError chain root target pose ≤ toleranceSq :=
  (solve?_spec chain root target toleranceSq id hit).2

end Gamelib.Animation.MotionChain
