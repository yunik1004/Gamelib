import Gamelib.Interaction.Focus.Basic
import Gamelib.Interaction.Focus.Outcome
import Gamelib.Verification.Reachability.Issues

namespace Gamelib.Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K] [Hashable I]
  [BEq S] [Hashable S] (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)
  (start : I) (keys : List K) (required : S → I → List K) (limit : Nat)

/-- Find the shortest accepted key sequence reaching a broken focus requirement.
The depth counts only setup presses. The failing key comes from the local
requirements and need not be a setup key. Invalid panels and unavailable starting
widgets return controller errors before search. -/
def diagnoseRequiredKeys :
    Except (FocusIssue I) (RouteReport (S × I) K (K × FocusIssue I)) := do
  let ui ← p.controller game plan start
  return ui.findStateIssue (p.firstKeyIssue game plan required) keys limit

variable {start keys required limit} {ui : System (S × I) K E}
  {report : RouteReport (S × I) K (K × FocusIssue I)}

private theorem keyReport_eq
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseRequiredKeys game plan start keys required limit = .ok report) :
    ui.findStateIssue (p.firstKeyIssue game plan required) keys limit = report := by
  unfold diagnoseRequiredKeys at checked
  rw [built] at checked
  exact Except.ok.inj checked

/-- The reported setup replays to the stated screen and focus position. The
diagnostic is the first unmet requirement there, in the supplied order. -/
theorem diagnoseRequiredKeys_found {path : List K} {x : S × I} {k : K} {why : FocusIssue I}
    (built : p.controller game plan start = .ok ui)
    (found : p.diagnoseRequiredKeys game plan start keys required limit =
      .ok (.found path x (k,why))) :
    ui.endpoint ui.initial path = some x ∧
      p.focusStep game plan x k = .error why ∧
      ∃ prior rest, required x.1 x.2 = prior ++ k :: rest ∧
        ∀ b ∈ prior, ∃ out, p.focusStep game plan x b = .ok out := by
  obtain ⟨setup,hit⟩ := ui.findStateIssue_found _ _ _ (p.keyReport_eq game plan built found)
  exact ⟨setup,p.firstKeyIssue_spec game plan hit⟩

variable [LawfulBEq S]

/-- Shortest paths and exclusion bounds range over the setup keys. Each
destination uses its own list of required keys. -/
theorem diagnoseRequiredKeys_spec
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseRequiredKeys game plan start keys required limit = .ok report) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧
      ∃ out, ui.replay path = some out ∧
        (p.requiredKeys game plan required).test out.state = false) limit report.route := by
  rw [← p.keyReport_eq game plan built checked]
  apply RouteResult.Spec.transfer (ui.findStateIssue_sound _ _ _)
  intro path
  simp [System.Reaches,Option.isSome_iff_ne_none,firstKeyIssue_eq_none]

/-- Every required key succeeds after any accepted setup covered by the result.
A cutoff covers setup lengths up to and including the search limit. -/
theorem diagnoseRequiredKeys_clear
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseRequiredKeys game plan start keys required limit = .ok report)
    {path : List K} (bound : report.route.ExcludesThrough limit path.length)
    (allowed : ∀ k ∈ path, k ∈ keys)
    {out : Change (S × I) E} (run : ui.replay path = some out)
    {k : K} (needed : k ∈ required out.state.1 out.state.2) :
    ∃ next, p.focusStep game plan out.state k = .ok next := by
  have cert := p.diagnoseRequiredKeys_spec game plan built checked
  have ok : (p.requiredKeys game plan required).test out.state = true := by
    rw [← Bool.not_eq_false]
    intro bad
    exact cert.excludes bound (Nat.le_refl _) ⟨allowed,out,run,bad⟩
  exact (p.requiredKeys_iff game plan required out.state).mp ok k needed

end Gamelib.Panel

namespace Gamelib

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

section Observed
variable {R : Type} (observe : A → Change S E → R)

variable [DecidableEq R] (expected : S → I → List (K × KeyOutcome I R))

variable [Hashable I] [BEq S] [Hashable S] (start : I) (keys : List K) (limit : Nat)

/-- Find a shortest accepted setup for a key that produces the wrong response.
Check the opening position at depth zero. The mismatching key is not part of
the setup. An invalid panel or unavailable start returns a controller error. -/
def diagnoseKeyMismatchBy :
    Except (FocusIssue I) (RouteReport (S × I) K (KeyMismatch I K R)) := do
  let ui ← p.controller game plan start
  return ui.findStateIssue (p.firstKeyMismatchBy game plan observe expected) keys limit

variable {start keys limit} {ui : System (S × I) K E}
  {report : RouteReport (S × I) K (KeyMismatch I K R)}

private theorem mismatchReportBy_eq
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseKeyMismatchBy game plan observe expected start keys limit = .ok report) :
    ui.findStateIssue (p.firstKeyMismatchBy game plan observe expected) keys limit = report := by
  unfold diagnoseKeyMismatchBy at checked
  rw [built] at checked
  exact Except.ok.inj checked

/-- The setup reaches the reported position and the first discrepancy there
is exactly the one returned by the search. -/
theorem diagnoseKeyMismatchBy_found {path : List K} {x : S × I} {issue : KeyMismatch I K R}
    (built : p.controller game plan start = .ok ui)
    (found : p.diagnoseKeyMismatchBy game plan observe expected start keys limit =
      .ok (.found path x issue)) :
    ui.endpoint ui.initial path = some x ∧ p.firstKeyMismatchBy game plan observe expected x = some issue :=
  ui.findStateIssue_found _ _ _ (p.mismatchReportBy_eq game plan observe expected built found)

variable [LawfulBEq S]

/-- Shortest paths and exclusions concern the supplied setup keys. The keys
tested at the destination come from the local expectations. -/
theorem diagnoseKeyMismatchBy_spec
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseKeyMismatchBy game plan observe expected start keys limit = .ok report) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧
      ∃ out, ui.replay path = some out ∧
        ∃ k want, (k,want) ∈ expected out.state.1 out.state.2 ∧
          p.keyOutcomeBy game plan observe out.state k ≠ want) limit report.route := by
  rw [← p.mismatchReportBy_eq game plan observe expected built checked]
  apply RouteResult.Spec.transfer (ui.findStateIssue_sound _ _ _)
  intro path
  simp [System.Reaches,Option.isSome_iff_ne_none,firstKeyMismatchBy_eq_none]

/-- Every local expectation holds after an accepted setup within the certified
bound, including expectations that a key must be rejected. -/
theorem diagnoseKeyMismatchBy_clear
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseKeyMismatchBy game plan observe expected start keys limit = .ok report)
    {path : List K} (bound : report.route.ExcludesThrough limit path.length)
    (allowed : ∀ k ∈ path, k ∈ keys)
    {out : Change (S × I) E} (run : ui.replay path = some out)
    {k : K} {want : KeyOutcome I R} (listed : (k,want) ∈ expected out.state.1 out.state.2) :
    p.keyOutcomeBy game plan observe out.state k = want := by
  apply Classical.byContradiction
  intro bad
  exact (p.diagnoseKeyMismatchBy_spec game plan observe expected built checked).excludes bound
    (Nat.le_refl _) ⟨allowed,out,run,k,want,listed,bad⟩

end Observed

variable [DecidableEq A] (expected : S → I → List (K × KeyOutcome I A))

variable [Hashable I] [BEq S] [Hashable S] (start : I) (keys : List K) (limit : Nat)

/-- Find a shortest accepted setup for a key that produces the wrong response.
Check the opening position at depth zero. The mismatching key is not part of
the setup. An invalid panel or unavailable start returns a controller error. -/
def diagnoseKeyMismatch :
    Except (FocusIssue I) (RouteReport (S × I) K (KeyMismatch I K A)) :=
  p.diagnoseKeyMismatchBy game plan (fun a _ => a) expected start keys limit

variable {start keys limit} {ui : System (S × I) K E}
  {report : RouteReport (S × I) K (KeyMismatch I K A)}

/-- The setup reaches the reported position and the first discrepancy there
is exactly the one returned by the search. -/
theorem diagnoseKeyMismatch_found {path : List K} {x : S × I} {issue : KeyMismatch I K A}
    (built : p.controller game plan start = .ok ui)
    (found : p.diagnoseKeyMismatch game plan expected start keys limit =
      .ok (.found path x issue)) :
    ui.endpoint ui.initial path = some x ∧ p.firstKeyMismatch game plan expected x = some issue :=
  p.diagnoseKeyMismatchBy_found game plan (fun a _ => a) expected built found

variable [LawfulBEq S]

/-- Shortest paths and exclusions concern the supplied setup keys. The keys
tested at the destination come from the local expectations. -/
theorem diagnoseKeyMismatch_spec
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseKeyMismatch game plan expected start keys limit = .ok report) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧
      ∃ out, ui.replay path = some out ∧
        ∃ k want, (k,want) ∈ expected out.state.1 out.state.2 ∧
          p.keyOutcome game plan out.state k ≠ want) limit report.route :=
  p.diagnoseKeyMismatchBy_spec game plan (fun a _ => a) expected built checked

/-- Every local expectation holds after an accepted setup within the certified
bound, including expectations that a key must be rejected. -/
theorem diagnoseKeyMismatch_clear
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseKeyMismatch game plan expected start keys limit = .ok report)
    {path : List K} (bound : report.route.ExcludesThrough limit path.length)
    (allowed : ∀ k ∈ path, k ∈ keys)
    {out : Change (S × I) E} (run : ui.replay path = some out)
    {k : K} {want : KeyOutcome I A} (listed : (k,want) ∈ expected out.state.1 out.state.2) :
    p.keyOutcome game plan out.state k = want :=
  p.diagnoseKeyMismatchBy_clear game plan (fun a _ => a) expected built checked bound allowed run listed

end Panel
end Gamelib
