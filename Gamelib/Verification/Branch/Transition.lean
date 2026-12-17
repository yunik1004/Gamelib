import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.Branch.Measurement

/-! Find the shortest accepted trace ending in a matching transition. -/

namespace Gamelib.System

variable {S A E : Type} (m : System S A E) (test : S → A → Change S E → Bool)

/-- Remember whether the last accepted input matched a transition predicate. -/
def track : System (S × Bool) A E := m.measureSteps false test

theorem track_replay {path : List A} {out : Change (S × Bool) E}
    (h : (m.track test).replay path = some out) :
    m.replay path = some ⟨out.state.1,out.signals⟩ :=
  m.measureSteps_replay false test h

/-- The final action must execute. Both the setup and the trigger use the supplied actions. -/
def Triggers (actions path : List A) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧ ∃ prior a before out,
    path = prior ++ [a] ∧ m.replay prior = some before ∧
    m.step before.state a = some out ∧ test before.state a out

theorem track_iff (actions path : List A) :
    (m.track test).Reaches actions Prod.snd path ↔ m.Triggers test actions path := by
  simpa [Triggers,track] using m.measureSteps_iff false test actions path id

variable [BEq S] [Hashable S] [DecidableEq A]

/-- The bound includes the action that triggers the transition. -/
def findTransition (actions : List A) (limit : Nat) : RouteResult A :=
  (m.track test).findRoute actions limit Prod.snd

def TransitionSpec (actions : List A) (limit : Nat) : RouteResult A → Prop :=
  RouteResult.Spec (m.Triggers test actions) limit

theorem findTransition_sound [LawfulBEq S] {actions : List A} {limit : Nat}
    {result : RouteResult A} (h : m.findTransition test actions limit = result) :
    m.TransitionSpec test actions limit result := by
  have ok := (m.track test).findRoute_sound (actions := actions) (goal := Prod.snd)
    (limit := limit) h
  exact RouteResult.Spec.transfer ok (m.track_iff test actions)

end Gamelib.System
