import Gamelib.Verification.Observation.Inputs

/-! Recover the setup, prior state and final response for a failing input. -/

namespace Gamelib

/-- A shortest failing attempt. The setup contains only accepted inputs that
passed the check. The final input contributes one more step to the search depth.
An accepted failure carries only that step's signals. -/
inductive InputReport (S A E D : Type) where
  | rejected (setup : List A) (before : S) (action : A) (issue : D)
  | failed (setup : List A) (before : S) (action : A) (after : S) (signals : List E) (issue : D)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

/-- Recover the original search result, including the failing attempt. -/
def InputReport.route {S A E D : Type} : InputReport S A E D → RouteResult A
  | .rejected setup _ a _ | .failed setup _ a _ _ _ => .found (setup ++ [a])
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

namespace InputReport
variable {S A E D F : Type}

/-- Both rejected and accepted failures carry a diagnostic. Check the route
for the search status when no diagnostic is present. -/
def diagnostic : InputReport S A E D → Option D
  | .rejected _ _ _ d | .failed _ _ _ _ _ d => some d
  | _ => none

/-- Transform only the diagnostic. The setup, attempted action, game response
and search status stay intact. -/
def map (f : D → F) : InputReport S A E D → InputReport S A E F
  | .rejected setup s a d => .rejected setup s a (f d)
  | .failed setup s a t events d => .failed setup s a t events (f d)
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

@[simp] theorem diagnostic_map (f : D → F) (report : InputReport S A E D) :
    (report.map f).diagnostic = report.diagnostic.map f := by cases report <;> rfl

@[simp] theorem route_map (f : D → F) (report : InputReport S A E D) :
    (report.map f).route = report.route := by cases report <;> rfl

@[simp] theorem map_id (report : InputReport S A E D) : report.map id = report := by
  cases report <;> rfl

theorem map_map {G : Type} (f : D → F) (g : F → G) (report : InputReport S A E D) :
    (report.map f).map g = report.map (g ∘ f) := by cases report <;> rfl

end InputReport

end Gamelib

namespace Gamelib.System
variable {S A E D : Type} (m : System S A E)
  (issue : S → A → Option (Change S E) → Option D)

private def inputReport : RouteResult A → InputReport S A E D
  | .found path =>
    let setup := path.dropLast
    match path.getLast?, m.endpoint m.initial setup with
    | some a, some s =>
      let out := m.step s a
      match issue s a out with
      | some d =>
        match out with
        | none => .rejected setup s a d
        | some c => .failed setup s a c.state c.signals d
      | none => .invalidCertificate
    | _, _ => .invalidCertificate
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

private theorem inputReport_map {F : Type} (f : D → F) (result : RouteResult A) :
    m.inputReport (fun s a out => (issue s a out).map f) result =
      (m.inputReport issue result).map f := by
  cases result with
  | found path =>
    simp only [inputReport]
    cases path.getLast? with
    | none => rfl
    | some a =>
      cases m.endpoint m.initial path.dropLast with
      | none => rfl
      | some s =>
        simp only
        cases issue s a (m.step s a) <;> cases m.step s a <;> rfl
  | unreachable | cutoff | invalidCertificate => rfl

section InputDiagnosis
variable [DecidableEq S] [Hashable S] [DecidableEq A] (actions : List A) (limit : Nat)

/-- Search for a shortest faulty attempt and recover the state immediately before
it. A rejected input is a failure only when the check returns a diagnostic. -/
def diagnoseInputIssue : InputReport S A E D :=
  m.inputReport issue (m.findInputIssue issue actions limit)

/-- The setup reaches the reported state without an earlier fault. The last
attempt produces the reported response and the first diagnostic on the trace. -/
def InputEvidence (setup : List A) (before : S) (a : A) (out : Option (Change S E)) (d : D) :
    Prop :=
  m.endpoint m.initial setup = some before ∧
    m.firstInputIssue issue m.initial setup = none ∧ m.step before a = out ∧
    issue before a out = some d ∧ m.firstInputIssue issue m.initial (setup ++ [a]) = some d

omit [DecidableEq S] [Hashable S] [DecidableEq A] in
private theorem inputReport_sound (result : RouteResult A)
    (valid : ∀ path, result = .found path →
      m.firstInputIssue issue m.initial path.dropLast = none ∧
      (m.firstInputIssue issue m.initial path).isSome) :
    let report := m.inputReport issue result
    report.route = result ∧
      match report with
      | .rejected setup s a d => m.InputEvidence issue setup s a none d
      | .failed setup s a t events d => m.InputEvidence issue setup s a (some ⟨t,events⟩) d
      | _ => True := by
  cases result with
  | found path =>
    obtain ⟨clean,hit⟩ := valid path rfl
    obtain ⟨setup,a,out,d,rfl,run,reason,first⟩ := m.firstInputIssue_last issue clean hit
    rw [List.dropLast_concat] at clean
    have reached : m.endpoint m.initial setup = some out.state := by rw [endpoint_eq,run]; rfl
    cases step : m.step out.state a <;> rw [step] at reason <;>
      simp [inputReport,List.getLast?_append,reached,step,reason,InputReport.route,
        InputEvidence,first,clean]
  | unreachable | cutoff | invalidCertificate => exact ⟨rfl,trivial⟩

/-- The report preserves the original path or exclusion status. Both failure
variants give exact evidence for the last attempt. -/
theorem diagnoseInputIssue_sound :
    let report := m.diagnoseInputIssue issue actions limit
    report.route = m.findInputIssue issue actions limit ∧
      match report with
      | .rejected setup s a d => m.InputEvidence issue setup s a none d
      | .failed setup s a t events d => m.InputEvidence issue setup s a (some ⟨t,events⟩) d
      | _ => True := by
  apply m.inputReport_sound
  exact fun _ found => m.findInputIssue_fault issue found

theorem diagnoseInputIssue_route :
    (m.diagnoseInputIssue issue actions limit).route = m.findInputIssue issue actions limit :=
  (m.diagnoseInputIssue_sound issue actions limit).1

/-- Recover the last attempted input and its actual response under state-dependent
choices. Rejected attempts can carry diagnostics without emitting game signals. -/
def diagnoseInputIssueBy (choices : S → List A) (depth : Nat) : InputReport S A E D :=
  m.inputReport issue (m.findInputIssueBy issue choices depth)

theorem diagnoseInputIssueBy_sound (choices : S → List A) (depth : Nat) :
    let report := m.diagnoseInputIssueBy issue choices depth
    report.route = m.findInputIssueBy issue choices depth ∧
      match report with
      | .rejected setup s a d => m.InputEvidence issue setup s a none d
      | .failed setup s a t events d => m.InputEvidence issue setup s a (some ⟨t,events⟩) d
      | _ => True := by
  apply m.inputReport_sound
  intro path found
  have cert := m.findInputIssueBy_sound issue choices depth
  rw [found] at cert
  exact cert.1.2

theorem diagnoseInputIssueBy_route (choices : S → List A) (depth : Nat) :
    (m.diagnoseInputIssueBy issue choices depth).route = m.findInputIssueBy issue choices depth :=
  (m.diagnoseInputIssueBy_sound issue choices depth).1

/-- Format the diagnostic after a fixed-list search without repeating the search. -/
theorem diagnoseInputIssue_map {F : Type} (f : D → F) :
    m.diagnoseInputIssue (fun s a out => (issue s a out).map f) actions limit =
      (m.diagnoseInputIssue issue actions limit).map f := by
  unfold diagnoseInputIssue
  rw [m.findInputIssue_congr _ issue (by simp),inputReport_map]

/-- The same relabeling law holds when each state offers different inputs. -/
theorem diagnoseInputIssueBy_map (choices : S → List A) (depth : Nat) {F : Type} (f : D → F) :
    m.diagnoseInputIssueBy (fun s a out => (issue s a out).map f) choices depth =
      (m.diagnoseInputIssueBy issue choices depth).map f := by
  unfold diagnoseInputIssueBy
  rw [m.findInputIssueBy_congr _ issue (by simp) choices,inputReport_map]

end InputDiagnosis

end Gamelib.System
