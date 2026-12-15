import Gamelib.Interaction.ScrollClear
import Gamelib.Verification.Reachability

namespace Gamelib

/-- Screen geometry after a focus transition. Companion frames use content
coordinates and fixed overlays use screen coordinates. -/
structure FocusScroll (S I : Type) where
  screen : S → Rect
  companions : S → I → List Rect := fun _ _ => []
  overlays : S → I → List Rect := fun _ _ => []

namespace FocusScroll

variable {I S P A K E : Type} [DecidableEq I]
  (layout : FocusScroll S I) (panel : Panel I S P A)

/-- Recompute the nearest offset after a move, activation or focus restoration. -/
def resolve (state : S × I) (current : Point2) : Except ScrollIssue Point2 :=
  match panel.focusFrame state.1 state.2 with
  | none => .error .unavailable
  | some target =>
    let v : ScrollView := ⟨panel.viewport,layout.screen state.1⟩
    v.resolveClear target (layout.companions state.1 state.2)
      (layout.overlays state.1 state.2) current

def CanShow (state : S × I) : Prop :=
  let v : ScrollView := ⟨panel.viewport,layout.screen state.1⟩
  ∃ t, panel.focusFrame state.1 state.2 = some t ∧
    ∃ offset, v.Clear (t :: layout.companions state.1 state.2)
      (layout.overlays state.1 state.2) offset

/-- Whether an offset exists is independent of the starting scroll position. -/
theorem resolve_iff (state : S × I) (current : Point2) :
    (layout.resolve panel state current).toOption.isSome ↔ layout.CanShow panel state := by
  unfold resolve CanShow
  cases h : panel.focusFrame state.1 state.2 with
  | none => simp [Except.toOption]
  | some t =>
    let v : ScrollView := ⟨panel.viewport,layout.screen state.1⟩
    let extra := layout.companions state.1 state.2
    let bars := layout.overlays state.1 state.2
    simp only [Option.some.injEq,exists_eq_left']
    change (v.revealClear t extra bars current).isSome ↔ ∃ offset, v.Clear (t :: extra) bars offset
    have spec := v.revealClear_spec t extra bars current
    cases e : v.revealClear t extra bars current <;> rw [e] at spec
    · simp [spec]
    · exact ⟨fun _ => ⟨_,spec.1⟩,fun _ => rfl⟩

variable (ui : System (S × I) K E) (keys : List K)

/-- A successful controller replay whose final target cannot be fully displayed. -/
def FailsAfter (path : List K) : Prop :=
  (∀ k ∈ path, k ∈ keys) ∧ ∃ out, ui.replay path = some out ∧ ¬layout.CanShow panel out.state

/-- Replay the keys and report the final state, widget and reason for a display failure.
Rejected replays and displayable endpoints both return none. -/
def diagnose (path : List K) : Option ((S × I) × ScrollIssue) := do
  let out ← ui.replay path
  match layout.resolve panel out.state (0,0) with
  | .ok _ => none
  | .error why => some (out.state,why)

theorem diagnose_iff (path : List K) :
    (layout.diagnose panel ui path).isSome ↔
      ∃ out, ui.replay path = some out ∧ ¬layout.CanShow panel out.state := by
  unfold diagnose
  cases h : ui.replay path with
  | none => simp
  | some out =>
    simp only [Option.some.injEq,exists_eq_left',← layout.resolve_iff panel _ (0,0)]
    cases e : layout.resolve panel out.state (0,0) <;> simp [Except.toOption,e]

variable [DecidableEq S] [Hashable S] [Hashable I] [DecidableEq K]

/-- Search controller states without enumerating pixel offsets. -/
def findIssue (limit : Nat) : RouteResult K :=
  ui.findRoute keys limit fun st => (layout.resolve panel st (0,0)).toOption.isNone

theorem findIssue_sound (limit : Nat) :
    RouteResult.Spec (layout.FailsAfter panel ui keys) limit (layout.findIssue panel ui keys limit) := by
  apply RouteResult.Spec.transfer (ui.findRoute_sound (actions := keys) (limit := limit)
    (goal := fun st => (layout.resolve panel st (0,0)).toOption.isNone) rfl)
  intro path
  simp only [System.Reaches,FailsAfter,← layout.resolve_iff panel _ (0,0)]
  simp

end FocusScroll
end Gamelib
