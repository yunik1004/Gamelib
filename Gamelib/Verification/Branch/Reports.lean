import Gamelib.Simulation.Dynamics.Basic

/-! List step diagnostics from a single replay up to and including the first rejection. -/

namespace Gamelib.System

variable {S A E : Type} (m : System S A E)

/-- A nonempty issue list from an accepted action or the first rejected action.
Indices count from zero, including accepted actions that produced no issues. -/
inductive StepReport (A Issue : Type) where
  | issues (index : Nat) (action : A) (items : List Issue)
  | rejected (index : Nat) (action : A)
  deriving Repr, DecidableEq

namespace StepReport
variable {D F : Type}

/-- Transform every item at the same step, retaining order and duplicates.
A rejected action has no items and keeps its index. -/
def map (f : D → F) : StepReport A D → StepReport A F
  | .issues i a items => .issues i a (items.map f)
  | .rejected i a => .rejected i a

@[simp] theorem map_id (report : StepReport A D) : report.map id = report := by
  cases report <;> simp [map]

theorem map_map {G : Type} (f : D → F) (g : F → G) (report : StepReport A D) :
    (report.map f).map g = report.map (g ∘ f) := by cases report <;> simp [map]

end StepReport

section Reports
variable {Issue : Type} (check : S → A → Change S E → List Issue)

private def collectSteps (s : S) (i : Nat) (acc : List (StepReport A Issue)) :
    List A → List (StepReport A Issue)
  | [] => acc.reverse
  | a :: rest =>
    match m.step s a with
    | none => (.rejected i a :: acc).reverse
    | some out =>
      let items := check s a out
      let next := if items.isEmpty then acc else .issues i a items :: acc
      collectSteps out.state (i+1) next rest

/-- Report every faulty step in input order. Stop at the first rejection and
include it after all earlier issues. Each step keeps the check's original item order. -/
def stepReports (path : List A) : List (StepReport A Issue) :=
  m.collectSteps check m.initial 0 [] path

/-- Formatting every diagnostic at collection time agrees with mapping the report list. -/
theorem stepReports_map (path : List A) {F : Type} (f : Issue → F) :
    m.stepReports (fun s a out => (check s a out).map f) path =
      (m.stepReports check path).map (StepReport.map f) := by
  have aux (xs : List A) (s : S) (i : Nat) (acc : List (StepReport A Issue)) :
      m.collectSteps (fun t a out => (check t a out).map f) s i (acc.map (StepReport.map f)) xs =
        (m.collectSteps check s i acc xs).map (StepReport.map f) := by
    induction xs generalizing s i acc with
    | nil => simp [collectSteps,List.map_reverse]
    | cons a rest ih =>
      cases step : m.step s a with
      | none => simp [collectSteps,step,List.map_reverse,StepReport.map]
      | some out =>
        cases eq : check s a out with
        | nil => simpa [collectSteps,step,eq] using ih out.state (i+1) acc
        | cons d ds =>
          simpa [collectSteps,step,eq,StepReport.map] using
            ih out.state (i+1) (.issues i a (d::ds) :: acc)
  exact aux path m.initial 0 []

private def reportsAt (i : Nat) (s : S) (a : A) (r : StepReport A Issue) : Prop :=
  match m.step s a with
  | none => r = .rejected i a
  | some out => check s a out ≠ [] ∧ r = .issues i a (check s a out)

private theorem mem_collectSteps (r : StepReport A Issue) (path : List A)
    (s : S) (i : Nat) (acc : List (StepReport A Issue)) :
    r ∈ m.collectSteps check s i acc path ↔ r ∈ acc ∨
      ∃ prior a rest t, path = prior ++ a :: rest ∧ m.endpoint s prior = some t ∧
        m.reportsAt check (i + prior.length) t a r := by
  induction path generalizing s i acc with
  | nil => simp [collectSteps]
  | cons b tail ih =>
    have split :
        (∃ prior a rest t, b :: tail = prior ++ a :: rest ∧ m.endpoint s prior = some t ∧
          m.reportsAt check (i + prior.length) t a r) ↔
        m.reportsAt check i s b r ∨
          ∃ out, m.step s b = some out ∧
            ∃ prior a rest t, tail = prior ++ a :: rest ∧ m.endpoint out.state prior = some t ∧
              m.reportsAt check (i + 1 + prior.length) t a r := by
      constructor
      · rintro ⟨_ | ⟨d,prior⟩,a,rest,t,eq,setup,hit⟩
        · simp [endpoint] at eq setup
          obtain ⟨rfl,rfl⟩ := eq
          subst t
          exact .inl hit
        · simp at eq
          obtain ⟨rfl,rfl⟩ := eq
          cases st : m.step s b with
          | none => simp [endpoint,st] at setup
          | some out =>
            exact .inr ⟨out,rfl,prior,a,rest,t,rfl,by simpa [endpoint,st] using setup,
              by simpa [Nat.add_assoc,Nat.add_comm 1] using hit⟩
      · rintro (hit | ⟨out,st,prior,a,rest,t,rfl,setup,hit⟩)
        · exact ⟨[],b,tail,s,rfl,rfl,hit⟩
        · exact ⟨b :: prior,a,rest,t,rfl,by simpa [endpoint,st] using setup,
            by simpa [Nat.add_assoc,Nat.add_comm 1] using hit⟩
    rw [split]
    cases st : m.step s b with
    | none => simp [collectSteps,reportsAt,st,or_comm]
    | some out =>
      simp only [collectSteps,st,ih]
      cases items : check s b out <;>
        simp [reportsAt,st,items,or_assoc,or_comm]

/-- Each report identifies an input reached by an accepted prefix. The report is
either the exact nonempty check result or the rejection of that input. -/
theorem mem_stepReports (path : List A) (r : StepReport A Issue) :
    r ∈ m.stepReports check path ↔
      ∃ prior a rest s, path = prior ++ a :: rest ∧ m.endpoint m.initial prior = some s ∧
        match m.step s a with
        | none => r = .rejected prior.length a
        | some out => check s a out ≠ [] ∧ r = .issues prior.length a (check s a out) := by
  simp [stepReports,mem_collectSteps,reportsAt]

/-- A rejected input appears in the report exactly when replay fails, even if
earlier steps had issues. -/
theorem stepReports_rejected_iff (path : List A) :
    (∃ i a, StepReport.rejected i a ∈ m.stepReports check path) ↔ m.replay path = none := by
  have fail : m.replay path = none ↔ m.endpoint m.initial path = none := by
    simp [endpoint_eq,replay]
  rw [fail]
  constructor
  · rintro ⟨i,a,hit⟩
    obtain ⟨prior,b,rest,s,rfl,setup,report⟩ := (m.mem_stepReports check path _).mp hit
    cases step : m.step s b with
    | none => simp [endpoint_append,setup,endpoint,step]
    | some c => simp [step] at report
  · intro rejected
    have split : ∀ s, m.endpoint s path = none →
        ∃ prior a rest t, path = prior ++ a :: rest ∧
          m.endpoint s prior = some t ∧ m.step t a = none := by
      clear rejected fail
      induction path with
      | nil => simp [endpoint]
      | cons a rest ih =>
        intro s h
        cases step : m.step s a with
        | none => exact ⟨[],a,rest,s,rfl,rfl,step⟩
        | some c =>
          obtain ⟨prior,b,tail,t,rfl,setup,stop⟩ :=
            ih c.state (by simpa [endpoint,step] using h)
          exact ⟨a :: prior,b,tail,t,rfl,by simpa [endpoint,step] using setup,stop⟩
    obtain ⟨prior,a,rest,t,rfl,setup,stop⟩ := split _ rejected
    exact ⟨prior.length,a,(m.mem_stepReports check _ _).mpr
      ⟨prior,a,rest,t,rfl,setup,by simp [stop]⟩⟩

end Reports

end Gamelib.System
