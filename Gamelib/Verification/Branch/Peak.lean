import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Branch.Measurement
import Gamelib.Verification.Reachability.Peak

/-! Maximize the score of an accepted transition or the opening score. -/

namespace Gamelib.System

variable {S A E : Type} (m : System S A E)

variable {V : Type} (base : V) (score : S → A → Change S E → V)

variable [DecidableEq V] [LE V] [DecidableLE V]

def StepPeakSpec (actions : List A) (limit : Nat) : PeakResult V A → Prop
  | .exact value path =>
    RouteResult.Spec (m.StepScore base score actions value) limit (.found path) ∧
    ∀ other xs, m.StepScore base score actions other xs → other ≤ value
  | .throughLimit value path =>
    RouteResult.Spec (m.StepScore base score actions value) limit (.found path) ∧
    ∀ other xs, xs.length ≤ limit → m.StepScore base score actions other xs → other ≤ value
  | .invalidCertificate => True

omit [LE V] [DecidableLE V] in
private theorem stepScore_iff (actions : List A) (value : V) (path : List A) :
    (m.measureSteps base score).Reaches actions (fun x => decide (x.2 = value)) path ↔
      m.StepScore base score actions value path := by
  simpa [StepScore] using m.measureSteps_iff base score actions path (fun x => decide (x = value))

variable [BEq S] [Hashable S] [Hashable V] [DecidableEq A]

/-- Maximize a transition score in a total order. The limit counts the scored step.
The search distinguishes arrivals at a state with different scores. -/
def stepPeak (actions : List A) (limit : Nat) : PeakResult V A :=
  (m.measureSteps base score).peak actions limit Prod.snd

theorem stepPeak_sound [LawfulBEq S] (actions : List A) (limit : Nat) :
    m.StepPeakSpec base score actions limit (m.stepPeak base score actions limit) := by
  have result := (m.measureSteps base score).peak_sound actions limit Prod.snd
  unfold stepPeak
  cases h : (m.measureSteps base score).peak actions limit Prod.snd <;> rw [h] at result
  case invalidCertificate => trivial
  case exact value path =>
    refine ⟨result.1.transfer (m.stepScore_iff base score actions value),?_⟩
    intro other xs ok
    obtain ⟨allowed,out,run,eq⟩ := (m.stepScore_iff base score actions other xs).mpr ok
    rw [← of_decide_eq_true eq]
    exact result.2 xs allowed out run
  case throughLimit value path =>
    refine ⟨result.1.transfer (m.stepScore_iff base score actions value),?_⟩
    intro other xs len ok
    obtain ⟨allowed,out,run,eq⟩ := (m.stepScore_iff base score actions other xs).mpr ok
    rw [← of_decide_eq_true eq]
    exact result.2 xs len allowed out run

/-- With full action coverage an exact peak bounds every enabled step at every reachable state. -/
theorem stepPeak_le [LawfulBEq S] {actions : List A} {limit : Nat} {value : V} {path : List A}
    (hit : m.stepPeak base score actions limit = .exact value path)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reachable : m.Reachable s) {a : A} {out : Change S E}
    (step : m.step s a = some out) : score s a out ≤ value := by
  have ok := m.stepPeak_sound base score actions limit
  rw [hit] at ok
  obtain ⟨xs,allowed,events,run⟩ := m.covered_trace covers reachable
  apply ok.2 _ (xs ++ [a])
  refine ⟨?_,Or.inr ⟨xs,a,⟨s,events⟩,out,rfl,run,step,rfl⟩⟩
  intro x hx
  rcases List.mem_append.mp hx with left | right
  · exact allowed x left
  · cases List.mem_singleton.mp right
    exact covers s reachable a out step

end Gamelib.System
