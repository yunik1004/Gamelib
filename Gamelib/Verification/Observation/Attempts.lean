import Gamelib.Simulation.Dynamics.Basic

/-! Check one trace of attempted inputs through the first rejection. -/

namespace Gamelib.System
variable {S A E D : Type} (m : System S A E)
  (issue : S → A → Option (Change S E) → Option D)

/-- Inspect each attempted input, including the first rejection. A rejection
ends the recording even when the rule allows it. -/
def firstInputIssue (s : S) : List A → Option D
  | [] => none
  | a :: rest =>
    let result := m.step s a
    match issue s a result with
    | some d => some d
    | none => result.bind fun out => firstInputIssue out.state rest

/-- Mapping the diagnostic preserves the first failing attempt, including a rejection. -/
theorem firstInputIssue_map (s : S) (path : List A) {F : Type} (f : D → F) :
    m.firstInputIssue (fun t a out => (issue t a out).map f) s path =
      (m.firstInputIssue issue s path).map f := by
  induction path generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [firstInputIssue,firstInputIssue]
    cases issue s a (m.step s a) <;> cases m.step s a <;> simp [ih]

/-- A clean prefix lets the final attempted input determine the diagnosis.
An earlier rejection leaves no endpoint and prevents the final attempt. -/
theorem firstInputIssue_append {s : S} {setup : List A}
    (clean : m.firstInputIssue issue s setup = none) (a : A) :
    m.firstInputIssue issue s (setup ++ [a]) =
      (m.endpoint s setup).bind fun t => issue t a (m.step t a) := by
  induction setup generalizing s with
  | nil =>
    simp [endpoint,firstInputIssue]
    cases issue s a (m.step s a) <;> simp
  | cons b rest ih =>
    cases step : m.step s b with
    | none =>
      cases h : issue s b none <;> simp [firstInputIssue,endpoint,step,h] at clean ⊢
    | some c =>
      cases h : issue s b (some c) <;> simp [firstInputIssue,endpoint,step,h] at clean ⊢
      exact ih clean

/-- When only the last attempt fails, the prefix replays to the state
that produced the diagnostic. The last input itself may be rejected. -/
theorem firstInputIssue_last {s : S} {path : List A}
    (clean : m.firstInputIssue issue s path.dropLast = none)
    (hit : (m.firstInputIssue issue s path).isSome) :
    ∃ setup a out d, path = setup ++ [a] ∧ m.runFrom s setup = some out ∧
      issue out.state a (m.step out.state a) = some d ∧
      m.firstInputIssue issue s path = some d := by
  rw [← List.reverse_reverse path] at clean hit ⊢
  generalize path.reverse = xs at clean hit ⊢
  cases xs with
  | nil => simp [firstInputIssue] at hit
  | cons a rest =>
    simp only [List.reverse_cons,List.dropLast_concat] at clean hit ⊢
    obtain ⟨d,first⟩ := Option.isSome_iff_exists.mp hit
    have check := first
    rw [m.firstInputIssue_append issue clean,endpoint_eq] at check
    obtain ⟨state,reached,reason⟩ := Option.bind_eq_some_iff.mp check
    obtain ⟨out,run,rfl⟩ := Option.map_eq_some_iff.mp reached
    exact ⟨_,a,out,d,rfl,run,reason,first⟩

/-- A fault on the final attempt makes the trace fail, whether the game accepts
that attempt or rejects it. An earlier fault may be reported first. -/
theorem input_issue_at_attempt {s : S} {path : List A} {out : Change S E} {a : A}
    (run : m.runFrom s path = some out)
    (failed : (issue out.state a (m.step out.state a)).isSome) :
    (m.firstInputIssue issue s (path ++ [a])).isSome := by
  induction path generalizing s out with
  | nil =>
    simp [runFrom] at run
    subst out
    obtain ⟨d,h⟩ := Option.isSome_iff_exists.mp failed
    simp [firstInputIssue,h]
  | cons b rest ih =>
    obtain ⟨next,last,first,tail,rfl⟩ := m.runFrom_cons_iff.mp run
    have hit := ih tail failed
    cases check : issue s b (some next) <;>
      simp [firstInputIssue,first,check,hit]

theorem input_issue_at_end {s : S} {path : List A} {out c : Change S E} {a : A}
    (run : m.runFrom s path = some out)
    (step : m.step out.state a = some c)
    (failed : (issue out.state a (some c)).isSome) :
    (m.firstInputIssue issue s (path ++ [a])).isSome :=
  m.input_issue_at_attempt issue run (by rwa [step])

end Gamelib.System
