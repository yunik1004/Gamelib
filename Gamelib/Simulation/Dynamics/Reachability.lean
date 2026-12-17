import Gamelib.Simulation.Dynamics.Basic

namespace Gamelib.System
variable {S A E : Type} (m : System S A E)

inductive Reachable : S → Prop where
  | start : Reachable m.initial
  | next {s : S} {a : A} {c : Change S E} :
    Reachable s → m.step s a = some c → Reachable c.state

theorem invariant (p : S → Prop) (base : p m.initial)
    (preserve : ∀ s a c, p s → m.step s a = some c → p c.state)
    {s : S} (h : m.Reachable s) : p s := by
  induction h with
  | start => exact base
  | next _ step ih => exact preserve _ _ _ ih step

/-- Prove a property of any successful run from a reachable state. The step
case supplies the accepted transition, the remaining run and its induction
hypothesis. For a replay from the initial state, use `.start` as the witness. -/
theorem runFrom_induct (property : S → List A → Change S E → Prop)
    (empty : ∀ s, m.Reachable s → property s [] ⟨s,[]⟩)
    (extend : ∀ s, m.Reachable s → ∀ a first, m.step s a = some first →
      ∀ rest last, m.runFrom first.state rest = some last →
        property first.state rest last →
        property s (a :: rest) ⟨last.state,first.signals ++ last.signals⟩)
    {s : S} {path : List A} {out : Change S E} (seen : m.Reachable s)
    (run : m.runFrom s path = some out) : property s path out := by
  induction path generalizing s out with
  | nil =>
    simp [runFrom] at run
    subst out
    exact empty s seen
  | cons a rest ih =>
    obtain ⟨first,last,step,tail,rfl⟩ := m.runFrom_cons_iff.mp run
    exact extend s seen a first step rest last tail (ih (.next seen step) tail)

theorem run_reachable {s : S} (h : m.Reachable s) {actions : List A}
    {c : Change S E} (run : m.runFrom s actions = some c) : m.Reachable c.state :=
  m.runFrom_induct (fun _ _ out => m.Reachable out.state)
    (fun _ seen => seen) (fun _ _ _ _ _ _ _ _ ih => ih) h run

/-- If each reachable transition appends the projected signals to a history,
every successful replay extends the initial history in emission order. -/
theorem replay_projection {X : Type} (history : S → List X) (project : E → List X)
    (extend : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c →
      history c.state = history s ++ c.signals.flatMap project)
    {path : List A} {out : Change S E} (run : m.replay path = some out) :
    history out.state = history m.initial ++ out.signals.flatMap project := by
  refine m.runFrom_induct (fun s _ c => history c.state = history s ++ c.signals.flatMap project)
    (by simp) ?_ .start run
  intro s seen a next step rest last _ ih
  simp [ih,extend s seen a next step]

/-- A state is reachable exactly when some finite recording ends there.
The recording may be empty and has no preset length or action alphabet. -/
theorem reachable_iff_replay (s : S) :
    m.Reachable s ↔ ∃ actions signals, m.replay actions = some ⟨s,signals⟩ := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨[],[],rfl⟩
    | @next s a c _ step ih =>
      obtain ⟨path,signals,run⟩ := ih
      refine ⟨path ++ [a],signals ++ c.signals,?_⟩
      unfold replay at *
      rw [run_append,run]
      simp [runFrom,step]
  · rintro ⟨actions,signals,run⟩
    exact m.run_reachable (c := ⟨s,signals⟩) .start run

end Gamelib.System
