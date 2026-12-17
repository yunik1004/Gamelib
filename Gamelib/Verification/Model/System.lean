import Gamelib.Verification.Reachability.Permitted
import Gamelib.Space.Network
import Gamelib.Verification.Model.Basic
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Core.Foundation.Checks

namespace Gamelib.System
variable {S A E : Type} (m : System S A E)

def model (states : List S) (choices : List A) : Model S :=
  ⟨states, fun s => choices.filterMap fun a => (m.step s a).map Change.state⟩

/-- Keep accepted actions in menu order, including repeated destinations. -/
def modelBy (states : List S) (choices : S → List A) : Model S :=
  ⟨states, fun s => (m.model states (choices s)).next s⟩

theorem modelBy_fixed (states : List S) (choices : List A) :
    m.modelBy states (fun _ => choices) = m.model states choices := rfl

/-- Each model edge comes from an accepted action in the supplied list. -/
theorem mem_modelBy_next (states : List S) (choices : S → List A) (s t : S) :
    t ∈ (m.modelBy states choices).next s ↔
      ∃ a ∈ choices s, ∃ signals, m.step s a = some ⟨t,signals⟩ := by
  simp only [modelBy,model,List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,step⟩
    cases h : m.step s a with
    | none => simp [h] at step
    | some c =>
      simp [h] at step
      subst t
      exact ⟨a,ha,c.signals,h⟩
  · rintro ⟨a,ha,signals,step⟩
    exact ⟨a,ha,by simp [step]⟩

/-- Each step uses an input available at its source. State enumeration matters
for model validation, but the transition function also runs outside that list. -/
theorem modelBy_path_iff_run (states : List S) (choices : S → List A) (s t : S) :
    PathTo (m.modelBy states choices).next s t ↔
      ∃ actions, m.Permitted choices s actions ∧ ∃ signals, m.runFrom s actions = some ⟨t,signals⟩ := by
  constructor
  · intro path
    induction path with
    | here => exact ⟨[],trivial,[],rfl⟩
    | step edge _ ih =>
      obtain ⟨a,ha,out,h⟩ := (m.mem_modelBy_next _ _ _ _).mp edge
      obtain ⟨actions,sub,signals,run⟩ := ih
      exact ⟨a::actions,⟨ha,by simp [h,sub]⟩,out ++ signals,by simp [runFrom,h,run]⟩
  · rintro ⟨actions,sub,signals,run⟩
    induction actions generalizing s t signals with
    | nil => simp [runFrom] at run; exact run.1 ▸ PathTo.here s
    | cons a rest ih =>
      obtain ⟨ha,sub⟩ := sub
      cases h : m.step s a with
      | none => simp [runFrom,h] at run
      | some c =>
        cases r : m.runFrom c.state rest with
        | none => simp [runFrom,h,r] at run
        | some tail =>
          simp [runFrom,h,r] at run
          rw [← run.1]
          exact .step ((m.mem_modelBy_next _ _ _ _).mpr ⟨a,ha,c.signals,h⟩)
            (ih c.state tail.state (sub c h) tail.signals r)

/-- Each model edge comes from an accepted action in the supplied list. -/
theorem mem_model_next (states : List S) (choices : List A) (s t : S) :
    t ∈ (m.model states choices).next s ↔
      ∃ a ∈ choices, ∃ signals, m.step s a = some ⟨t,signals⟩ := by
  exact m.mem_modelBy_next states (fun _ => choices) s t

/-- A path uses exactly the permitted input alphabet. State enumeration matters
for model validation, but the transition function also runs outside that list. -/
theorem model_path_iff_run (states : List S) (choices : List A) (s t : S) :
    PathTo (m.model states choices).next s t ↔
      ∃ actions ⊆ choices, ∃ signals, m.runFrom s actions = some ⟨t,signals⟩ := by
  rw [← m.modelBy_fixed states choices]
  rw [m.modelBy_path_iff_run]
  constructor
  · rintro ⟨xs,allowed,out,h⟩
    exact ⟨xs,(m.permitted_fixed_run choices h).mp allowed,out,h⟩
  · rintro ⟨xs,sub,out,h⟩
    exact ⟨xs,(m.permitted_fixed_run choices h).mpr sub,out,h⟩

theorem reachable_iff_modelBy_path (states : List S) (choices : S → List A)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ choices s) (t : S) :
    m.Reachable t ↔ PathTo (m.modelBy states choices).next m.initial t := by
  rw [m.reachable_iff_replay,m.modelBy_path_iff_run]
  exact ⟨fun ⟨xs,out,h⟩ => ⟨xs,m.run_coveredBy covers .start h,out,h⟩,
    fun ⟨xs,_,out,h⟩ => ⟨xs,out,h⟩⟩

theorem reachable_iff_model_path (states : List S) (choices : List A)
    (complete : ∀ a, a ∈ choices) (t : S) :
    m.Reachable t ↔ PathTo (m.model states choices).next m.initial t := by
  exact m.reachable_iff_modelBy_path states (fun _ => choices) (fun _ _ a _ _ => complete a) t

end Gamelib.System

namespace Gamelib.System
variable {S A E : Type} [DecidableEq S] (m : System S A E)

/-- Check the initial state, transition closure under each menu, and the rule
on every listed state. This check does not establish menu coverage. -/
def certifiesBy (states : List S) (choices : S → List A) (rule : Check S) :=
  states.contains m.initial && (m.modelBy states choices).valid && states.all rule.test

theorem certifiedBy_replay (states : List S) (choices : S → List A) (rule : Check S)
    (ok : m.certifiesBy states choices rule) {xs : List A} {out : Change S E}
    (allowed : m.Permitted choices m.initial xs) (run : m.replay xs = some out) :
    rule.test out.state = true := by
  simp only [certifiesBy,Bool.and_eq_true,List.contains_iff_mem] at ok
  exact (m.modelBy states choices).invariant ok.1.2 ok.1.1
    ((m.modelBy_path_iff_run _ _ _ _).mpr ⟨xs,allowed,out.signals,run⟩) rule ok.2

theorem certifiedBy (states : List S) (choices : S → List A) (rule : Check S)
    (ok : m.certifiesBy states choices rule)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ choices s)
    {s : S} (reachable : m.Reachable s) : rule.test s = true := by
  obtain ⟨xs,out,run⟩ := (m.reachable_iff_replay s).mp reachable
  exact m.certifiedBy_replay states choices rule ok (m.run_coveredBy covers .start run) run

/-- A finite inductive enclosure may include unreachable states. -/
def certifies (states : List S) (actions : List A) (rule : Check S) :=
  states.contains m.initial && (m.model states actions).valid && states.all rule.test

theorem certified (states : List S) (actions : List A) (rule : Check S)
    (ok : m.certifies states actions rule) (complete : ∀ a, a ∈ actions)
    {s : S} (reachable : m.Reachable s) : rule.test s = true := by
  exact m.certifiedBy states (fun _ => actions) rule ok (fun _ _ a _ _ => complete a) reachable

end Gamelib.System
