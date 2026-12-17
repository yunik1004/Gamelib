import Gamelib.Verification.Disclosure.Observations
import Gamelib.Core.Distribution
import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Compact
import Gamelib.Core.Probability.Conditional

/-! Compute posterior distributions or query a single event after a sequence of clues. -/

namespace Gamelib.Disclosure

variable {S T P H : Type} [BEq P] [DecidableEq H]
variable (observe : T → S → P) (secret : S → H) (cases : List S)

variable (prior : Distribution S)

/-- Condition on all observations, then merge scenarios with the same secret.
A history of zero prior probability has no posterior. -/
def posterior (steps : List T) (actual : S) : Option (Distribution H) :=
  (prior.given (fun s => observations observe steps s == observations observe steps actual)).map
    fun d => (d.map secret).compact

theorem posterior_isSome (steps : List T) (actual : S) :
    (posterior observe secret prior steps actual).isSome ↔
      0 < prior.probability (fun s =>
        steps.map (fun t => observe t s) == steps.map (fun t => observe t actual)) := by
  rw [posterior,Option.isSome_map]
  exact Distribution.given_isSome _ _

theorem posterior_probability {steps : List T} {actual : S} {d : Distribution H}
    (hit : posterior observe secret prior steps actual = some d) (test : H → Bool) :
    let same := fun s => steps.map (fun t => observe t s) == steps.map (fun t => observe t actual)
    d.probability test =
      (prior.probability fun s => same s && test (secret s)) / prior.probability same := by
  obtain ⟨selected,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [Distribution.probability_compact]
  exact (Distribution.expectation_map selected secret _).trans
    (Distribution.probability_given ok (fun s => test (secret s)))

/-- Probability of a single event without grouping scenarios by secret.
A history with no matching positive weight returns none. -/
def posteriorProbability? (steps : List T) (actual : S) (test : H → Bool) :=
  prior.probabilityGiven? (fun s => sameHistory observe steps s actual) (fun s => test (secret s))

theorem posteriorProbability_eq (steps : List T) (actual : S) (test : H → Bool) :
    posteriorProbability? observe secret prior steps actual test =
      (posterior observe secret prior steps actual).map (·.probability test) := by
  simp only [posteriorProbability?,Distribution.probabilityGiven?,sameHistory_eq,posterior]
  cases prior.given (fun s => observations observe steps s == observations observe steps actual) with
  | none => rfl
  | some d =>
    simp only [Option.map_some,Distribution.probability_compact]
    exact congrArg some (Distribution.expectation_map d secret (fun h => if test h then 1 else 0)).symm

end Gamelib.Disclosure
