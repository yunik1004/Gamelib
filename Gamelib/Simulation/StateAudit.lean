import Gamelib.Simulation.Dynamics.Basic

/-! Audit the initial game state and each state reached by a recorded input. -/

namespace Gamelib.System

/-- Input indices start at zero. A rejection carries the state before the input.
An accepted input that fails the check carries the resulting state. -/
inductive StateIssue (S A I : Type) where
  | initial (state : S) (issue : I)
  | rejected (index : Nat) (state : S) (action : A)
  | after (index : Nat) (action : A) (state : S) (issue : I)
  deriving DecidableEq, Repr

variable {S A E I : Type} (game : System S A E) (check : S → Option I)

private def scanStates (s : S) (index : Nat) : List A → Option (StateIssue S A I)
  | [] => none
  | a :: rest =>
    match game.step s a with
    | none => some (.rejected index s a)
    | some c =>
      match check c.state with
      | some issue => some (.after index a c.state issue)
      | none => scanStates c.state (index+1) rest

/-- Check the initial state even on an empty path. Stop at the first rejected
input or state for which `check` returns an issue. Discard emitted signals. -/
def firstStateIssue? (path : List A) : Option (StateIssue S A I) :=
  match check game.initial with
  | some issue => some (.initial game.initial issue)
  | none => game.scanStates check game.initial 0 path

private theorem scanStates_eq_none (s : S) (index : Nat) (path : List A) :
    check s = none ∧ game.scanStates check s index path = none ↔
      ∀ pre, pre <+: path → ∃ t, game.endpoint s pre = some t ∧ check t = none := by
  induction path generalizing s index with
  | nil => simp [endpoint,scanStates]
  | cons a rest ih =>
    constructor
    · rintro ⟨ok,scan⟩ pre h
      rcases List.prefix_cons_iff.mp h with rfl | ⟨tail,rfl,sub⟩
      · exact ⟨s,rfl,ok⟩
      cases step : game.step s a with
      | none => simp [scanStates,step] at scan
      | some c =>
        rw [endpoint,step]
        apply (ih c.state (index+1)).mp _ tail sub
        cases test : check c.state <;> simp [scanStates,step,test] at scan ⊢
        exact scan
    · intro all
      have ok := all [] (by simp)
      refine ⟨by simpa [endpoint] using ok,?_⟩
      have next (tail) (h : tail <+: rest) := all (a :: tail) ((List.prefix_cons_inj a).mpr h)
      cases step : game.step s a with
      | none => simpa [endpoint,step] using next [] (by simp)
      | some c =>
        obtain ⟨pass,scan⟩ := (ih c.state (index+1)).mpr (by
          intro tail h
          simpa only [endpoint,step] using next tail h)
        simp [scanStates,step,pass,scan]

/-- Every prefix, including the empty path and the full recording, must reach
a state that passes the check. -/
theorem firstStateIssue?_eq_none (path : List A) :
    game.firstStateIssue? check path = none ↔
      ∀ pre, pre <+: path → ∃ t, game.endpoint game.initial pre = some t ∧ check t = none := by
  rw [← game.scanStates_eq_none check game.initial 0 path]
  cases h : check game.initial <;> simp [firstStateIssue?,h]

private theorem scanStates_spec {s : S} {i : Nat} {path : List A} {hit : StateIssue S A I}
    (found : game.scanStates check s i path = some hit) :
    ∃ pre a rest t, path = pre ++ a :: rest ∧
      game.scanStates check s i pre = none ∧ game.endpoint s pre = some t ∧
      match game.step t a with
      | none => hit = .rejected (i + pre.length) t a
      | some c => ∃ issue, check c.state = some issue ∧
          hit = .after (i + pre.length) a c.state issue := by
  induction path generalizing s i with
  | nil => simp [scanStates] at found
  | cons a xs ih =>
    cases step : game.step s a with
    | none =>
      refine ⟨[],a,xs,s,rfl,rfl,rfl,?_⟩
      simpa [step] using (show hit = .rejected i s a by simpa [scanStates,step] using found.symm)
    | some c =>
      cases test : check c.state with
      | some issue =>
        refine ⟨[],a,xs,s,rfl,rfl,rfl,?_⟩
        simp [step,test]
        simpa [scanStates,step,test] using found.symm
      | none =>
        obtain ⟨pre,b,rest,t,rfl,ok,reach,bad⟩ :=
          ih (s := c.state) (i := i+1) (by simpa [scanStates,step,test] using found)
        refine ⟨a :: pre,b,rest,t,rfl,by simp [scanStates,step,test,ok],
          by simp [endpoint,step,reach],?_⟩
        simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using bad

/-- A report identifies either a failing initial state or the input immediately
after a passing prefix. The prefix length gives the original input index. -/
theorem firstStateIssue?_spec {path : List A} {hit : StateIssue S A I}
    (found : game.firstStateIssue? check path = some hit) :
    (∃ issue, check game.initial = some issue ∧ hit = .initial game.initial issue) ∨
    ∃ pre a rest t, path = pre ++ a :: rest ∧
      game.firstStateIssue? check pre = none ∧ game.endpoint game.initial pre = some t ∧
      match game.step t a with
      | none => hit = .rejected pre.length t a
      | some c => ∃ issue, check c.state = some issue ∧ hit = .after pre.length a c.state issue := by
  cases test : check game.initial with
  | some issue => exact .inl ⟨issue,rfl,by simpa [firstStateIssue?,test] using found.symm⟩
  | none =>
    simp only [firstStateIssue?,test] at found
    right
    simpa only [firstStateIssue?,test,Nat.zero_add] using game.scanStates_spec check found

end Gamelib.System
