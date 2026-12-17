import Gamelib.Space.Passage.Basic
import Gamelib.Verification.Reachability.Search

/-! Find a shortest route for a fixed footprint and certify the result. -/

namespace Gamelib.FloorPlan
variable (plan : FloorPlan)

def system (size start : Point2) : System Point2 GridMove Empty where
  initial := start
  step p a := (plan.advance size p a).map fun q => ⟨q,[]⟩

private def goal (size target p : Point2) := p == target && plan.fits size p

/-- Minimize the number of moves. Invalid endpoints rule out a route at any depth. -/
def route (size start target : Point2) (moves : List GridMove) (limit : Nat) :=
  if plan.fits size start && plan.fits size target then
    (plan.system size start).findRoute moves limit (plan.goal size target)
  else .unreachable

def Traverses (size start target : Point2) (moves path : List GridMove) : Prop :=
  (∀ a ∈ path, a ∈ moves) ∧ plan.follow size start path = some target

private theorem reaches_iff (size start target : Point2) (moves path : List GridMove) :
    (plan.system size start).Reaches moves (plan.goal size target) path ↔
      plan.Traverses size start target moves path := by
  apply and_congr_right
  intro allowed
  clear allowed
  unfold System.replay
  suffices ∀ p, (∃ out, (plan.system size start).runFrom p path = some out ∧
      plan.goal size target out.state = true) ↔ plan.follow size p path = some target from
    this start
  induction path with
  | nil => intro p; simp [System.runFrom,follow,goal,and_comm]
  | cons a rest ih =>
    intro p
    cases step : plan.advance size p a with
    | none => simp [System.runFrom,system,step,follow]
    | some r =>
      have eq : (plan.system size start).step p a = some ⟨r,[]⟩ := by simp [system,step]
      simp only [follow,step,Option.bind_some,← ih r]
      cases run : (plan.system size start).runFrom r rest <;> simp [System.runFrom,eq,run]

def RouteSpec (size start target : Point2) (moves : List GridMove) (limit : Nat) :
    RouteResult GridMove → Prop :=
  RouteResult.Spec (plan.Traverses size start target moves) limit

theorem route_sound {size start target : Point2} {moves : List GridMove} {limit : Nat}
    {result : RouteResult GridMove} (h : plan.route size start target moves limit = result) :
    plan.RouteSpec size start target moves limit result := by
  unfold route at h
  split at h
  · have ok := (plan.system size start).findRoute_sound (actions := moves)
      (goal := plan.goal size target) (limit := limit) h
    exact RouteResult.Spec.transfer ok (plan.reaches_iff size start target moves)
  · rename_i invalid
    subst result
    intro path hit
    apply invalid
    simpa only [Bool.and_eq_true] using plan.follow_endpoints hit.2

theorem unreachable_larger {small big start target : Point2} {moves : List GridMove}
    {limit : Nat} (h : plan.route small start target moves limit = .unreachable)
    (w : 0 < small.1 ∧ small.1 ≤ big.1) (t : 0 < small.2 ∧ small.2 ≤ big.2) :
    ∀ path, ¬ plan.Traverses big start target moves path :=
  fun path hit => plan.route_sound h path ⟨hit.1,plan.follow_smaller w t hit.2⟩

end Gamelib.FloorPlan
