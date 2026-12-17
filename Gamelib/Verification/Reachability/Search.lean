import Gamelib.Verification.Reachability.Certificate
import Gamelib.Verification.Reachability.Explore
import Gamelib.Verification.Reachability.Path

/-! Check candidate routes and exclude shorter paths. -/

namespace Gamelib.System

variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)

/-- Check the returned path and exclude shorter paths. A cutoff rules out goals
through the inclusive limit. Unreachable rules them out at every depth. -/
def findRouteBy [DecidableEq A] (actions : S → List A) (limit : Nat) (goal : S → Bool) :
    RouteResult A :=
  let result := Internal.search m true actions limit goal
  let candidate := match result.path with
    | some path => RouteResult.found path
    | none => if result.reached.complete then .unreachable else .cutoff
  if m.checkRouteBy actions limit goal result.depth candidate then candidate
  else .invalidCertificate

theorem findRouteBy_sound [LawfulBEq S] [DecidableEq A] {actions : S → List A} {limit : Nat}
    {goal : S → Bool} {result : RouteResult A} (h : m.findRouteBy actions limit goal = result) :
    RouteResult.Spec (m.ReachesBy actions goal) limit result := by
  subst result
  suffices ∀ depth candidate, RouteResult.Spec (m.ReachesBy actions goal) limit
      (if m.checkRouteBy actions limit goal depth candidate then candidate else .invalidCertificate)
      from this _ _
  intro depth candidate
  split
  · rename_i checked
    exact m.checkRouteBy_sound checked
  · trivial

/-- Search with the same choices at every state. -/
def findRoute [DecidableEq A] (actions : List A) (limit : Nat) (goal : S → Bool) :
    RouteResult A :=
  m.findRouteBy (fun _ => actions) limit goal

theorem findRoute_sound [LawfulBEq S] [DecidableEq A] {actions : List A} {limit : Nat}
    {goal : S → Bool} {result : RouteResult A} (h : m.findRoute actions limit goal = result) :
    m.RouteSpec actions limit goal result := by
  apply RouteResult.Spec.transfer (m.findRouteBy_sound (actions := fun _ => actions)
    (limit := limit) (goal := goal) h)
  exact m.reachesBy_fixed actions goal

/-- If the choices include every enabled input at each reachable state,
the search guarantees hold for all successful replays. -/
theorem findRouteBy_sound_of_coverage [LawfulBEq S] [DecidableEq A]
    {actions : S → List A} {limit : Nat} {goal : S → Bool} {result : RouteResult A}
    (h : m.findRouteBy actions limit goal = result)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions s) :
    RouteResult.Spec (fun path => ∃ out, m.replay path = some out ∧ goal out.state = true)
      limit result := by
  apply RouteResult.Spec.transfer (m.findRouteBy_sound h)
  intro path
  refine ⟨And.right,fun success => ⟨?_,success⟩⟩
  obtain ⟨out,run,_⟩ := success
  exact m.run_coveredBy covers .start run

/-- Exclude the goal from every reachable state under state-dependent coverage. -/
theorem findRouteBy_unreachable [LawfulBEq S] [DecidableEq A]
    {actions : S → List A} {limit : Nat} {goal : S → Bool}
    (h : m.findRouteBy actions limit goal = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions s)
    {s : S} (reachable : m.Reachable s) : goal s = false := by
  obtain ⟨path,events,run⟩ := (m.reachable_iff_replay s).mp reachable
  exact Bool.eq_false_iff.mpr fun yes =>
    m.findRouteBy_sound_of_coverage h covers path ⟨⟨s,events⟩,run,yes⟩

/-- If the action list covers every enabled step from a reachable state,
an unreachable result excludes the goal on the full system. -/
theorem findRoute_unreachable [LawfulBEq S] [DecidableEq A] {actions : List A} {limit : Nat}
    {goal : S → Bool} (h : m.findRoute actions limit goal = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reachable : m.Reachable s) : goal s = false := by
  exact m.findRouteBy_unreachable (actions := fun _ => actions) (limit := limit) h covers reachable

end Gamelib.System
