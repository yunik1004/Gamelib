import Gamelib.Simulation.Dynamics.Basic

namespace Gamelib.System
variable {S A E : Type} (m : System S A E)

/-- Recover a record from the input sequence when every step along that sequence
updates the record as specified. The step proof may use the entire preceding path. -/
theorem run_record {R : Type} (read : S → R) (update : R → A → R)
    {start : S} {path : List A} {out : Change S E}
    (run : m.runFrom start path = some out)
    (check : ∀ prior a rest s c, path = prior ++ a :: rest →
      m.endpoint start prior = some s → m.step s a = some c →
      read c.state = update (read s) a) :
    read out.state = path.foldl update (read start) := by
  have endState := m.endpoint_eq start path
  rw [run,Option.map_some] at endState
  clear run
  induction path generalizing start with
  | nil =>
    simp [endpoint] at endState
    rw [endState]
    rfl
  | cons a rest ih =>
    cases step : m.step start a with
    | none => simp [endpoint,step] at endState
    | some next =>
      have first := check [] a rest start next rfl rfl step
      rw [List.foldl_cons,← first]
      apply ih (start := next.state)
      · intro prior b tail s c split setup ok
        apply check (a :: prior) b tail s c (by simp [split]) _ ok
        simpa [endpoint,step] using setup
      · simpa [endpoint,step] using endState

/-- Lift a one-step event audit to any accepted trace. The observer recovers
the final record from the starting record and the emitted signals alone. -/
theorem audit_runFrom {R : Type} (valid : S → Prop) (record : S → R)
    (observe : R → E → Option R)
    (check : ∀ s a c, valid s → m.step s a = some c →
      valid c.state ∧ c.signals.foldlM observe (record s) = some (record c.state))
    {s : S} {actions : List A} {out : Change S E} (start : valid s)
    (run : m.runFrom s actions = some out) :
    valid out.state ∧ out.signals.foldlM observe (record s) = some (record out.state) := by
  induction actions generalizing s out with
  | nil =>
    simp [runFrom] at run
    cases run
    exact ⟨start,rfl⟩
  | cons a rest ih =>
    obtain ⟨c,next,first,tail,rfl⟩ := m.runFrom_cons_iff.mp run
    obtain ⟨vc,hc⟩ := check _ _ _ start first
    obtain ⟨vt,ht⟩ := ih vc tail
    exact ⟨vt,by simp [List.foldlM_append,hc,ht]⟩

/-- If each step appends exactly its new receipts without duplicates, the
same holds for any accepted continuation of a saved receipt list. -/
theorem run_receipts {K : Type} (record : S → List K) (receipt : E → Option K)
    (check : ∀ s a c, (record s).Nodup → m.step s a = some c →
      record c.state = record s ++ c.signals.filterMap receipt ∧ (record c.state).Nodup)
    {s : S} {path : List A} {out : Change S E} (valid : (record s).Nodup)
    (run : m.runFrom s path = some out) :
    record out.state = record s ++ out.signals.filterMap receipt ∧ (record out.state).Nodup := by
  induction path generalizing s out with
  | nil =>
    simp [runFrom] at run
    cases run
    simp [valid]
  | cons a rest ih =>
    obtain ⟨c,tail,h,t,rfl⟩ := m.runFrom_cons_iff.mp run
    obtain ⟨eq,nd⟩ := check _ _ _ valid h
    obtain ⟨last,done⟩ := ih nd t
    exact ⟨by simp [last,eq,List.filterMap_append],done⟩

end Gamelib.System
