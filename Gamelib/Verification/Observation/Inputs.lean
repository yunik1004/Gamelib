import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.Observation.Attempts

/-! Search fixed or state-dependent input lists for a shortest failing attempt. -/

namespace Gamelib.System
variable {S A E D : Type} (m : System S A E)
  (issue : S → A → Option (Change S E) → Option D)

-- None records a detected issue. Keep it absorbing so a suffix cannot hide
-- an earlier failure. A rejection without an issue stops the search branch.
private def monitorInputs : System (Option S) A Unit :=
  ⟨some m.initial,fun current a =>
    match current with
    | none => some ⟨none,[]⟩
    | some s =>
      let result := m.step s a
      if (issue s a result).isSome then some ⟨none,[]⟩
      else result.map fun out => ⟨some out.state,[]⟩⟩

private theorem monitor_failed (path : List A) :
    (m.monitorInputs issue).endpoint none path = some none := by
  induction path with
  | nil => rfl
  | cons a rest ih => exact ih

private theorem monitor_iff (s : S) (path : List A) :
    (m.monitorInputs issue).endpoint (some s) path = some none ↔
      (m.firstInputIssue issue s path).isSome := by
  induction path generalizing s with
  | nil => simp [endpoint,firstInputIssue]
  | cons a rest ih =>
    rw [endpoint,firstInputIssue]
    cases h : issue s a (m.step s a) with
    | some d =>
      have step : (m.monitorInputs issue).step (some s) a = some ⟨none,[]⟩ := by
        simp [monitorInputs,h]
      simp [step,monitor_failed]
    | none =>
      cases run : m.step s a with
      | none =>
        have step : (m.monitorInputs issue).step (some s) a = none := by
          rw [run] at h
          simp [monitorInputs,run,h]
        simp [step]
      | some out =>
        have step : (m.monitorInputs issue).step (some s) a = some ⟨some out.state,[]⟩ := by
          rw [run] at h
          simp [monitorInputs,run,h]
        simp [step,ih]

/-- Find a shortest failing input sequence. The limit includes the last input,
which may be rejected. Diagnostics need no equality or hashing instance. -/
def findInputIssue [DecidableEq S] [Hashable S] [DecidableEq A]
    (actions : List A) (limit : Nat) : RouteResult A :=
  (m.monitorInputs issue).findRoute actions limit Option.isNone

private theorem monitorInputs_congr {F : Type} (other : S → A → Option (Change S E) → Option F)
    (agree : ∀ s a, (issue s a (m.step s a)).isSome = (other s a (m.step s a)).isSome) :
    m.monitorInputs issue = m.monitorInputs other := by
  unfold monitorInputs
  congr 1
  funext x a
  cases x <;> simp [agree]

/-- Changing diagnostic payloads preserves the exact search result, including
tie order, when every attempted input has the same failure status. -/
theorem findInputIssue_congr [DecidableEq S] [Hashable S] [DecidableEq A]
    {F : Type} (other : S → A → Option (Change S E) → Option F)
    (agree : ∀ s a, (issue s a (m.step s a)).isSome = (other s a (m.step s a)).isSome)
    (actions : List A) (limit : Nat) :
    m.findInputIssue issue actions limit = m.findInputIssue other actions limit := by
  rw [findInputIssue,findInputIssue,m.monitorInputs_congr issue other agree]

theorem findInputIssue_sound [DecidableEq S] [Hashable S] [DecidableEq A]
    (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      (m.firstInputIssue issue m.initial path).isSome)
      limit (m.findInputIssue issue actions limit) := by
  apply RouteResult.Spec.transfer ((m.monitorInputs issue).findRoute_sound rfl)
  intro path
  unfold Reaches
  rw [← m.monitor_iff issue m.initial path,endpoint_eq]
  simp [replay,Option.map_eq_some_iff,show (m.monitorInputs issue).initial = some m.initial from rfl]

section LocalAttempts
variable (choices : S → List A)

private def attempts : Option S → List A
  | some s => choices s
  | none => []

-- The monitor has no choices after a fault, so its permitted paths cannot
-- contain inputs after the first fault. A clean rejection stops both runs.
private theorem monitor_permitted (s : S) (setup : List A) (a : A) :
    (m.monitorInputs issue).Permitted (attempts choices) (some s) (setup ++ [a]) ↔
      m.Permitted choices s (setup ++ [a]) ∧ m.firstInputIssue issue s setup = none := by
  induction setup generalizing s with
  | nil => simp [Permitted,attempts,firstInputIssue]
  | cons b rest ih =>
    simp only [List.cons_append,Permitted,firstInputIssue,attempts]
    cases st : m.step s b with
    | none =>
      cases chk : issue s b none with
      | none => simp [monitorInputs,st,chk]
      | some d =>
        cases rest <;> simp [monitorInputs,st,chk,Permitted,attempts]
    | some c =>
      cases chk : issue s b (some c) with
      | none =>
        have step : (m.monitorInputs issue).step (some s) b = some ⟨some c.state,[]⟩ := by
          simp [monitorInputs,st,chk]
        simp [step,ih,and_assoc]
      | some d =>
        cases rest <;> simp [monitorInputs,st,chk,Permitted,attempts]

/-- Search inputs offered at each state. Include disallowed attempts in the
choice list when checking how the game responds to them. A rejection ends the
branch. The depth counts the failing attempt. -/
def findInputIssueBy [DecidableEq S] [Hashable S] [DecidableEq A] (limit : Nat) : RouteResult A :=
  (m.monitorInputs issue).findRouteBy (attempts choices) limit Option.isNone

/-- Relabeling faults preserves the route and tie order under local choices. -/
theorem findInputIssueBy_congr [DecidableEq S] [Hashable S] [DecidableEq A]
    {F : Type} (other : S → A → Option (Change S E) → Option F)
    (agree : ∀ s a, (issue s a (m.step s a)).isSome = (other s a (m.step s a)).isSome)
    (choices : S → List A) (limit : Nat) :
    m.findInputIssueBy issue choices limit = m.findInputIssueBy other choices limit := by
  rw [findInputIssueBy,findInputIssueBy,m.monitorInputs_congr issue other agree]

/-- The last attempt is the first fault, and every attempted input belongs to
the list for its source state. Exclusion bounds concern only those paths. -/
theorem findInputIssueBy_sound [DecidableEq S] [Hashable S] [DecidableEq A] (limit : Nat) :
    RouteResult.Spec (fun path => m.Permitted choices m.initial path ∧
      m.firstInputIssue issue m.initial path.dropLast = none ∧
      (m.firstInputIssue issue m.initial path).isSome)
      limit (m.findInputIssueBy issue choices limit) := by
  apply RouteResult.Spec.transfer ((m.monitorInputs issue).findRouteBy_sound rfl)
  intro path
  unfold ReachesBy
  rw [← m.monitor_iff issue m.initial path,endpoint_eq]
  have start : (m.monitorInputs issue).initial = some m.initial := rfl
  rw [← List.reverse_reverse path]
  cases path.reverse with
  | nil => simp [replay,start,runFrom]
  | cons a setup =>
    simp [List.reverse_cons,start,m.monitor_permitted,replay,Option.map_eq_some_iff,and_assoc]

end LocalAttempts

/-- A fixed-list witness has a clean setup and a faulty last attempt. -/
theorem findInputIssue_fault [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions : List A} {limit : Nat} {path : List A}
    (found : m.findInputIssue issue actions limit = .found path) :
    m.firstInputIssue issue m.initial path.dropLast = none ∧
    (m.firstInputIssue issue m.initial path).isSome := by
  have cert := m.findInputIssue_sound issue actions limit
  rw [found] at cert
  obtain ⟨⟨allowed,hit⟩,_,shortest⟩ := cert
  refine ⟨?_,hit⟩
  cases eq : m.firstInputIssue issue m.initial path.dropLast with
  | none => rfl
  | some d =>
    have le := shortest path.dropLast
      ⟨fun a mem => allowed a ((List.dropLast_prefix path).subset mem),by simp [eq]⟩
    cases path <;> simp [firstInputIssue] at le hit <;> omega

/-- The last input explains the diagnostic. Every earlier input replays. -/
theorem findInputIssue_last [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions : List A} {limit : Nat} {path : List A}
    (found : m.findInputIssue issue actions limit = .found path) :
    ∃ setup a out d, path = setup ++ [a] ∧ m.replay setup = some out ∧
      issue out.state a (m.step out.state a) = some d ∧
      m.firstInputIssue issue m.initial path = some d := by
  obtain ⟨clean,hit⟩ := m.findInputIssue_fault issue found
  exact m.firstInputIssue_last issue clean hit

/-- The last input explains the diagnostic. Every earlier input replays. -/
theorem findInputIssueBy_last [DecidableEq S] [Hashable S] [DecidableEq A]
    {choices : S → List A} {limit : Nat} {path : List A}
    (found : m.findInputIssueBy issue choices limit = .found path) :
    ∃ setup a out d, path = setup ++ [a] ∧ m.replay setup = some out ∧
      issue out.state a (m.step out.state a) = some d ∧
      m.firstInputIssue issue m.initial path = some d := by
  have cert := m.findInputIssueBy_sound issue choices limit
  rw [found] at cert
  exact m.firstInputIssue_last issue cert.1.2.1 cert.1.2.2

end Gamelib.System
