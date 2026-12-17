import Gamelib.Interaction.ScrollClear

/-! Resolve focused controls against screen geometry and fixed overlays. -/

namespace Gamelib

/-- Screen geometry after a focus transition. Companion frames use content
coordinates and fixed overlays use screen coordinates. -/
structure FocusScroll (S I : Type) where
  screen : S → Rect
  companions : S → I → List Rect := fun _ _ => []
  overlays : S → I → List Rect := fun _ _ => []

namespace FocusScroll

variable {I S P A : Type} [DecidableEq I]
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

end FocusScroll
end Gamelib
