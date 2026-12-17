import Gamelib.Verification.Focus.Audit
import Gamelib.Verification.FlowRoute.Search

/-! Reproduce a focus trap with a shortest movement recording. -/

namespace Gamelib.Panel

variable {I S P K A : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (plan : FocusPlan I S K A) (s : S)
  (start : I) (keys : List K) (exits : List I)

/-- A movement recording reaches a widget with no route to an exit on this device. -/
def TrapsFocus (path : List K) : Prop :=
  (∀ k ∈ path, k ∈ keys) ∧ ∃ out,
    (p.movement plan s start).replay path = some out ∧
    ¬ ∃ exit ∈ exits, p.CanNavigate plan s keys out.state exit

variable [Hashable I] (limit : Nat)

/-- Find a shortest recording that traps focus, breaking ties in move declaration
order. Report the endpoint and every widget still reachable from it. Only the entry
recording is subject to the inclusive key limit. -/
def diagnoseFocusTrap : Except (FocusIssue I) (RouteReport I K (List I)) := do
  let table ← p.focusTable plan s start keys
  return table.diagnoseStranded start exits limit

variable {start keys exits limit}

/-- A cutoff excludes traps through the limit. An unreachable result rules
them out at any depth. A failed certificate gives no guarantee. -/
theorem diagnoseFocusTrap_spec {report : RouteReport I K (List I)}
    (checked : p.diagnoseFocusTrap plan s start keys exits limit = .ok report) :
    RouteResult.Spec (p.TrapsFocus plan s start keys exits) limit report.route := by
  unfold diagnoseFocusTrap at checked
  cases built : p.focusTable plan s start keys with
  | error => rw [built] at checked; contradiction
  | ok table =>
    rw [built] at checked
    cases checked
    apply RouteResult.Spec.transfer (table.diagnoseStranded_sound start exits limit)
    intro path
    have escape (i : I) : (∃ ys t, t ∈ exits ∧ table.follow i ys = some t) ↔
        ∃ t ∈ exits, p.CanNavigate plan s keys i t := by
      simp only [← p.focusTable_navigate plan s keys built]
      grind
    simp only [Transitions.Strands, escape]
    simp only [p.focusTable_follow plan s keys built, TrapsFocus]
    grind

/-- Replay reaches the reported widget. The region contains exactly its possible
movement destinations, with no duplicates or exits. -/
theorem diagnoseFocusTrap_found {path : List K} {widget : I} {region : List I}
    (found : p.diagnoseFocusTrap plan s start keys exits limit =
      .ok (.found path widget region)) :
    (∀ k ∈ path, k ∈ keys) ∧
    (∃ out, (p.movement plan s start).replay path = some out ∧ out.state = widget) ∧
    region.Nodup ∧ (∀ i, i ∈ region ↔ p.CanNavigate plan s keys widget i) ∧
    ∀ i ∈ region, i ∉ exits := by
  unfold diagnoseFocusTrap at found
  cases built : p.focusTable plan s start keys with
  | error => rw [built] at found; contradiction
  | ok table =>
    rw [built] at found
    have result : table.diagnoseStranded start exits limit = .found path widget region :=
      Except.ok.inj found
    obtain ⟨run,unique,all,blocked⟩ := table.diagnoseStranded_found result
    obtain ⟨allowed,replay⟩ := (p.focusTable_follow plan s keys built _ _ _).mp run
    exact ⟨allowed,replay,unique,
      fun i => (all i).trans (p.focusTable_navigate plan s keys built widget i),blocked⟩

/-- The full audit includes all widgets in the diagnosed trap. -/
theorem diagnoseFocusTrap_subset {path : List K} {widget : I} {region : List I}
    {report : Transitions.Audit I K}
    (found : p.diagnoseFocusTrap plan s start keys exits limit =
      .ok (.found path widget region))
    (checked : p.focusPlanAudit plan s start keys exits = .ok report) :
    region ⊆ report.stranded := by
  unfold diagnoseFocusTrap at found
  unfold focusPlanAudit at checked
  cases built : p.focusTable plan s start keys with
  | error => rw [built] at found; contradiction
  | ok table =>
    rw [built] at found checked
    cases checked
    exact table.diagnoseStranded_subset (start := start) (goals := exits)
      (limit := limit) (path := path) (s := widget) (Except.ok.inj found) _

end Gamelib.Panel
