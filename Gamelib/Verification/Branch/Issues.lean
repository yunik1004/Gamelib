import Gamelib.Simulation.Dynamics.Inspection
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Branch.Reports
import Gamelib.Verification.Branch.Transition

/-! Search for a failing accepted step and prove coverage of earlier actions. -/

namespace Gamelib.System

variable {S A E : Type} (m : System S A E) [BEq S] [Hashable S] [DecidableEq A]

section StepIssues

variable {Issue : Type} (issues : S → A → Change S E → List Issue)

/-- Search for the shortest accepted input sequence whose final step has at least one issue.
The inclusive limit counts the failing step. An empty trace cannot report a step issue. -/
def findStepIssues (actions : List A) (limit : Nat) : RouteResult A :=
  m.findTransition (fun s a out => !(issues s a out).isEmpty) actions limit

/-- A witness replays to a nonempty report. Rejected inputs produce no report.
The shortest-path and exclusion guarantees range over the supplied actions. -/
theorem findStepIssues_sound [LawfulBEq S] {actions : List A} {limit : Nat}
    {result : RouteResult A} (h : m.findStepIssues issues actions limit = result) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ report, m.inspectLast [] issues path = some report ∧ report ≠ []) limit result := by
  apply RouteResult.Spec.transfer (m.findTransition_sound
    (fun s a out => !(issues s a out).isEmpty) (actions := actions) (limit := limit) h)
  intro path
  constructor
  · rintro ⟨allowed,prior,a,before,out,rfl,run,step,hit⟩
    exact ⟨allowed,issues before.state a out,by simp [inspectLast_append,run,step],by simpa using hit⟩
  · rintro ⟨allowed,report,run,nonempty⟩
    have score := (m.stepScore_iff_inspectLast [] issues actions report path).mpr ⟨allowed,run⟩
    rcases score.2 with ⟨_,eq⟩ | ⟨prior,a,before,out,eq,pre,step,hit⟩
    · exact absurd eq.symm nonempty
    · exact ⟨allowed,prior,a,before,out,eq,pre,step,by simp [hit,nonempty]⟩

/-- Apply a search certificate to one accepted step after any searched prefix.
The length bound includes the step itself. -/
theorem findStepIssues_clear_after [LawfulBEq S] {actions prior : List A} {limit : Nat}
    {a : A} (bound : (m.findStepIssues issues actions limit).ExcludesThrough limit (prior.length + 1))
    (allowed : ∀ b ∈ prior ++ [a], b ∈ actions)
    {s : S} (setup : m.endpoint m.initial prior = some s)
    {out : Change S E} (step : m.step s a = some out) : issues s a out = [] := by
  by_cases clear : issues s a out = []
  · exact clear
  exfalso
  have sound := m.findStepIssues_sound issues (actions := actions) (limit := limit) rfl
  apply sound.excludes bound (xs := prior ++ [a]) (by simp)
  exact ⟨allowed,issues s a out,by simp [inspectLast,List.getLast?_append,setup,step],clear⟩

/-- A covered, accepted replay has no reports. A search for issues on accepted
steps cannot certify that the game accepts the requested inputs. -/
theorem findStepIssues_reports [LawfulBEq S] {actions path : List A} {limit : Nat}
    (bound : (m.findStepIssues issues actions limit).ExcludesThrough limit path.length)
    (allowed : ∀ a ∈ path, a ∈ actions)
    {out : Change S E} (run : m.replay path = some out) :
    m.stepReports issues path = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨prior,a,rest,s,split,setup,hit⟩ := (m.mem_stepReports issues path r).mp hr
  cases step : m.step s a with
  | none =>
    have endState : m.endpoint m.initial path = some out.state := by
      rw [endpoint_eq,← replay,run]; rfl
    simp [split,endpoint_append,setup,endpoint,step] at endState
  | some c =>
    rw [step] at hit
    apply hit.1
    apply m.findStepIssues_clear_after issues (actions := actions) (limit := limit) _ _ setup step
    · exact bound.mono (by simp [split])
    · intro b hb
      apply allowed
      rw [split,← List.singleton_append,← List.append_assoc]
      exact List.mem_append_left _ hb

/-- With full action coverage, an unreachable result rules out issues on every
enabled transition from every reachable state. -/
theorem findStepIssues_clear [LawfulBEq S] {actions : List A} {limit : Nat}
    (h : m.findStepIssues issues actions limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reachable : m.Reachable s) {a : A} {out : Change S E}
    (step : m.step s a = some out) : issues s a out = [] := by
  obtain ⟨xs,allowed,events,run⟩ := m.covered_trace covers reachable
  apply m.findStepIssues_clear_after issues (actions := actions) (limit := limit)
    (prior := xs) _ _ _ step
  · rw [h]
    trivial
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact allowed b hb
    · cases List.mem_singleton.mp hb
      exact covers s reachable a out step
  · rw [endpoint_eq,run]
    rfl

end StepIssues

end Gamelib.System
