import Gamelib.Simulation.Dynamics.Basic

/-! Restrict return moves and describe paths that reach a goal. -/

namespace Gamelib.System

variable {S A E : Type} (m : System S A E)

/-- Keep a transition only when its source, input and full result pass the rule. -/
def permitting (allow : S → A → Change S E → Bool) : System S A E :=
  ⟨m.initial,fun s a => (m.step s a).filter (allow s a)⟩

theorem permitting_run {allow : S → A → Change S E → Bool}
    {s : S} {path : List A} {out : Change S E}
    (hit : (m.permitting allow).runFrom s path = some out) :
    m.runFrom s path = some out := by
  induction path generalizing s out with
  | nil => exact hit
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [runFrom,permitting,step] at hit
    | some c =>
      by_cases ok : allow s a c
      · have move : (m.permitting allow).step s a = some c := by
          simp [permitting,step,ok]
        cases tail : (m.permitting allow).runFrom c.state rest with
        | none => simp [runFrom,move,tail] at hit
        | some last =>
          simp [runFrom,move,tail] at hit
          subst out
          simp [runFrom,step,ih tail]
      · simp [runFrom,permitting,step,Option.filter,ok] at hit

def Escapes (actions : List A) (goal : S → Bool) (s : S) (path : List A) :=
  (∀ a ∈ path, a ∈ actions) ∧ ∃ out, m.runFrom s path = some out ∧ goal out.state

/-- Replay an unrestricted setup followed by a permitted return. Setup signals
precede return signals, even when the two legs emit identical events. -/
theorem replay_permitting_append {allow : S → A → Change S E → Bool}
    {setup rest : List A} {entry last : Change S E}
    (run : m.replay setup = some entry)
    (back : (m.permitting allow).runFrom entry.state rest = some last) :
    m.replay (setup ++ rest) = some ⟨last.state,entry.signals ++ last.signals⟩ := by
  unfold replay at run ⊢
  simp [run_append,run,m.permitting_run back]

end Gamelib.System
