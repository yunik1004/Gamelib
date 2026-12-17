import Gamelib.Verification.Reachability.Permitted
import Gamelib.Verification.Model.Basic
import Gamelib.Verification.Model.CTL
import Gamelib.Verification.Model.Lasso
import Gamelib.Verification.Model.System
import Gamelib.Verification.Progress

/-! Finite models, temporal formulas, repeating traces and system certificates. -/

namespace Gamelib.Progress
variable {S : Type} (p : Progress S)

/-- Retain the listed states and transitions, including duplicate entries. -/
def model : Model S := ⟨p.states,p.next⟩

variable [DecidableEq S] [Hashable S]

theorem playable_iff (start : S) :
    p.model.playable start p.goal ↔ p.model.valid ∧ start ∈ p.states ∧ p.SoftlockFree start :=
  p.model.playable_iff start p.goal

/-- A decreasing escape edge suffices. The finite checker also requires distinct states. -/
theorem playable (ok : p.valid) (unique : p.states.Nodup) {start : S} (hs : start ∈ p.states) :
    p.model.playable start p.goal := by
  exact (p.playable_iff start).mpr
    ⟨p.model.valid_iff.mpr ⟨unique,fun s h => (ok s h).1⟩,hs,p.safe ok hs⟩

end Gamelib.Progress

namespace Gamelib.System
variable {S A E : Type} [DecidableEq S] [Hashable S] (m : System S A E)

/-- Every accepted recording using each state’s menu admits a continuation to a goal.
Both recordings may be empty. The checker also validates the declared state space. -/
theorem modelBy_playable_iff (states : List S) (choices : S → List A) (goal : S → Bool) :
    (m.modelBy states choices).playable m.initial goal ↔
      (m.modelBy states choices).valid ∧ m.initial ∈ states ∧
      ∀ actions, m.Permitted choices m.initial actions → ∀ c, m.replay actions = some c →
        ∃ more, m.Permitted choices c.state more ∧ ∃ d, m.runFrom c.state more = some d ∧ goal d.state := by
  rw [Model.playable_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro safe actions sub c replay
    obtain ⟨t,path,done⟩ := safe c.state ((m.modelBy_path_iff_run _ _ _ _).mpr
      ⟨actions,sub,c.signals,replay⟩)
    obtain ⟨more,allowed,out,run⟩ := (m.modelBy_path_iff_run _ _ _ _).mp path
    exact ⟨more,allowed,⟨t,out⟩,run,done⟩
  · intro safe s path
    obtain ⟨actions,sub,out,replay⟩ := (m.modelBy_path_iff_run _ _ _ _).mp path
    obtain ⟨more,allowed,d,run,done⟩ := safe actions sub ⟨s,out⟩ replay
    exact ⟨d.state,(m.modelBy_path_iff_run _ _ _ _).mpr ⟨more,allowed,d.signals,run⟩,done⟩


/-- If every reachable state offers all accepted inputs, the model checks
continuations for unrestricted play, including paths beyond the goal. -/
theorem modelBy_playable_iff_of_coverage (states : List S) (choices : S → List A) (goal : S → Bool)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ choices s) :
    (m.modelBy states choices).playable m.initial goal ↔
      (m.modelBy states choices).valid ∧ m.initial ∈ states ∧
      ∀ s, m.Reachable s → ∃ more d, m.runFrom s more = some d ∧ goal d.state := by
  rw [Model.playable_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro safe s reach
    obtain ⟨t,path,done⟩ := safe s ((m.reachable_iff_modelBy_path states choices covers s).mp reach)
    obtain ⟨more,_,out,run⟩ := (m.modelBy_path_iff_run _ _ _ _).mp path
    exact ⟨more,⟨t,out⟩,run,done⟩
  · intro safe s path
    have reach := (m.reachable_iff_modelBy_path states choices covers s).mpr path
    obtain ⟨more,d,run,done⟩ := safe s reach
    exact ⟨d.state,(m.modelBy_path_iff_run _ _ _ _).mpr
      ⟨more,m.run_coveredBy covers reach run,d.signals,run⟩,done⟩

theorem model_playable_iff (states : List S) (choices : List A) (goal : S → Bool) :
    (m.model states choices).playable m.initial goal ↔
      (m.model states choices).valid ∧ m.initial ∈ states ∧
      ∀ actions ⊆ choices, ∀ c, m.replay actions = some c →
        ∃ more ⊆ choices, ∃ d, m.runFrom c.state more = some d ∧ goal d.state := by
  simp only [← m.modelBy_fixed states choices]
  rw [m.modelBy_playable_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro safe actions sub c replay
    obtain ⟨more,allowed,d,run,done⟩ := safe actions
      ((m.permitted_fixed_run choices replay).mpr sub) c replay
    exact ⟨more,(m.permitted_fixed_run choices run).mp allowed,d,run,done⟩
  · intro safe actions allowed c replay
    obtain ⟨more,sub,d,run,done⟩ := safe actions
      ((m.permitted_fixed_run choices replay).mp allowed) c replay
    exact ⟨more,(m.permitted_fixed_run choices run).mpr sub,d,run,done⟩

end Gamelib.System
