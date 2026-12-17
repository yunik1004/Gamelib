import Gamelib.Verification.Focus.Basic
import Gamelib.Verification.Flow

/-! Audit a single focus scope using the movement keys available on one device. -/

namespace Gamelib.Panel

variable {I S P K A : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (plan : FocusPlan I S K A) (s : S)

/-- The table and the movement controller agree on every recording, including
failures. Movement never activates a widget or changes the screen. -/
theorem movement_endpoint (start i : I) (path : List K) :
    (p.movement plan s start).endpoint i path =
      ((plan.moves s).restrictTo (p.focusScope plan s)).follow i path := by
  induction path generalizing i with
  | nil => rfl
  | cons key rest ih =>
    rw [System.endpoint, movement_step]
    cases h : ((plan.moves s).restrictTo (p.focusScope plan s)).step i key <;>
      simp [Transitions.follow,h] at ih ⊢
    exact ih _

variable (keys : List K)

/-- Some sequence of device keys moves focus from `start` to `dest`.
The empty sequence stays at the starting widget. -/
def CanNavigate (start dest : I) : Prop :=
  ∃ path, (∀ k ∈ path, k ∈ keys) ∧ ∃ out,
    (p.movement plan s start).replay path = some out ∧ out.state = dest

/-- Build the movement table for a device. Reject invalid panels and starting
widgets outside the live scope before resolving movement keys. -/
def focusTable (start : I) (keys : List K) : Except (FocusIssue I) (Transitions I K) :=
  let live := p.focusScope plan s
  if !p.valid then .error .invalidPanel
  else if !live.contains start then .error (.unavailable start)
  else .ok (((plan.moves s).restrictTo live).onlyActions keys)

/-- Following the table from any widget agrees with replay using the device keys. -/
theorem focusTable_follow {start : I} {table : Transitions I K}
    (built : p.focusTable plan s start keys = .ok table) (src dest : I) (path : List K) :
    table.follow src path = some dest ↔
      (∀ k ∈ path, k ∈ keys) ∧ ∃ out,
        (p.movement plan s src).replay path = some out ∧ out.state = dest := by
  simp only [focusTable] at built
  split at built
  · contradiction
  split at built
  · contradiction
  cases built
  rw [Transitions.follow_onlyActions, ← p.movement_endpoint plan s src,
    System.endpoint_eq, Option.map_eq_some_iff]
  rfl

theorem focusTable_navigate {start : I} {table : Transitions I K}
    (built : p.focusTable plan s start keys = .ok table) (src dest : I) :
    (∃ path, table.follow src path = some dest) ↔ p.CanNavigate plan s keys src dest :=
  exists_congr (p.focusTable_follow plan s keys built src dest)

/-- Audit movement without a depth bound. Reject invalid panels and unavailable
starts. An exit outside the scope appears in `undeclared`. Collisions count only
retained rows. A blocked first destination prevents all fallback moves. -/
def focusPlanAudit (start : I) (keys : List K) (exits : List I) :
    Except (FocusIssue I) (Transitions.Audit I K) := do
  let table ← p.focusTable plan s start keys
  return table.audit (p.focusScope plan s) start exits

/-- The report lists exactly the live widgets unreachable by device input
and the reachable widgets from which no device input leads to an exit. -/
theorem focusPlanAudit_spec {start : I} {exits : List I} {report : Transitions.Audit I K}
    (checked : p.focusPlanAudit plan s start keys exits = .ok report) (i : I) :
    (i ∈ report.unreachable ↔
      i ∈ p.focusScope plan s ∧ ¬ p.CanNavigate plan s keys start i) ∧
    (i ∈ report.stranded ↔ p.CanNavigate plan s keys start i ∧
      ¬ ∃ exit ∈ exits, p.CanNavigate plan s keys i exit) := by
  unfold focusPlanAudit at checked
  cases built : p.focusTable plan s start keys <;> rw [built] at checked
  · contradiction
  cases checked
  simp only [Transitions.mem_unreachable, Transitions.mem_stranded, Transitions.path_iff_follow,
    p.focusTable_navigate plan s keys built, and_self]

end Gamelib.Panel
