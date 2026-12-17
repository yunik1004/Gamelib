import Gamelib.Interaction.Access.Target
import Gamelib.Space.Clearance.Largest

namespace Gamelib.Panel
variable {I S K A : Type} [DecidableEq I]
variable [DecidableEq A] (p : Panel I S K A)
variable (s : S) (id : I) (control : K) (expected : A) (size : Point2)

/-- Return the named widget frame only on a valid panel with a live widget. -/
def activeFrame : Option Rect := do
  guard p.valid
  let w ← p.widgets.find? fun w => w.id == id
  guard (w.visible s && w.enabled s)
  return w.frame

/-- Search the widget frame for an area where every point triggers the expected
action through this widget. A disabled overlay still intercepts input. -/
def actionArea : Option Rect := do
  let frame ← p.activeFrame s id
  frame.findPatch size fun pt => (p.diagnose s ⟨id,control,pt,expected⟩).isNone

def ActionArea (area : Rect) : Prop :=
  p.valid ∧ ∃ w, (p.widgets.find? fun w => w.id == id) = some w ∧
    w.visible s ∧ w.enabled s ∧ area.width = size.1 ∧ area.height = size.2 ∧
    w.frame.fits area ∧ ∀ pt, area.contains pt →
      (p.top s pt).map Widget.id = some id ∧
      p.binding.resolve s ⟨(),control,pt⟩ = some expected

/-- Lift a fixed-size patch finder to the named widget. The finder must
test the same widget and action at every point of the candidate. -/
theorem actionOnFrame_spec (find : Rect → Option Rect)
    (ok : ∀ frame : Rect, match find frame with
      | some r => frame.Patch size
          (fun pt => (p.diagnose s ⟨id,control,pt,expected⟩).isNone) r
      | none => ∀ r, ¬ frame.Patch size
          (fun pt => (p.diagnose s ⟨id,control,pt,expected⟩).isNone) r) :
    match (p.activeFrame s id).bind find with
    | some area => p.ActionArea s id control expected size area
    | none => ∀ area, ¬ p.ActionArea s id control expected size area := by
  unfold activeFrame
  cases valid : p.valid with
  | false => simp [guard,failure,ActionArea,valid]
  | true =>
    cases h : p.widgets.find? fun w => w.id == id with
    | none => simp [guard,failure,ActionArea,valid,h]
    | some w =>
      by_cases live : w.visible s ∧ w.enabled s
      · have spec := ok w.frame
        simp [guard,failure,live.1,live.2]
        cases found : find w.frame <;> rw [found] at spec <;>
          simpa [ActionArea,valid,h,live.1,live.2,Rect.Patch,diagnose_iff] using spec
      · simp [guard,failure,ActionArea,valid,h,live]
        exact fun _ v e => (live ⟨v,e⟩).elim

theorem actionArea_spec :
    match p.actionArea s id control expected size with
    | some area => p.ActionArea s id control expected size area
    | none => ∀ area, ¬ p.ActionArea s id control expected size area :=
  p.actionOnFrame_spec s id control expected size _ (fun frame => frame.findPatch_spec size _)

theorem actionArea_iff :
    (p.actionArea s id control expected size).isSome ↔
      ∃ area, p.ActionArea s id control expected size area := by
  have spec := p.actionArea_spec s id control expected size
  cases h : p.actionArea s id control expected size <;> rw [h] at spec
  · exact iff_of_false (by simp) (fun ⟨a,ok⟩ => spec a ok)
  · exact iff_of_true rfl ⟨_,spec⟩

/-- Lift a patch search on the active frame to an action area guarantee. -/
theorem largestOnFrame_spec (find : Rect → Option (Nat × Rect))
    (ok : ∀ frame : Rect, Rect.LargestSpec size (fun dims => frame.Patch dims
      (fun pt => (p.diagnose s ⟨id,control,pt,expected⟩).isNone)) (find frame)) :
    Rect.LargestSpec size (p.ActionArea s id control expected) ((p.activeFrame s id).bind find) := by
  unfold activeFrame
  cases valid : p.valid with
  | false => simp [guard,failure,ActionArea,valid,Rect.LargestSpec]
  | true =>
    cases h : p.widgets.find? fun w => w.id == id with
    | none => simp [guard,failure,ActionArea,valid,h,Rect.LargestSpec]
    | some w =>
      by_cases live : w.visible s ∧ w.enabled s
      · have eq : p.ActionArea s id control expected = (fun dims => w.frame.Patch dims
            (fun pt => (p.diagnose s ⟨id,control,pt,expected⟩).isNone)) := by
          funext dims area
          simp [ActionArea,valid,h,live.1,live.2,Rect.Patch,diagnose_iff]
        rw [eq]
        simpa [guard,live.1,live.2] using ok w.frame
      · simp [guard,failure,ActionArea,valid,h,live,Rect.LargestSpec]
        exact fun _ _ _ v e => (live ⟨v,e⟩).elim

/-- Largest positive integer multiple of the base dimensions that sends the action. -/
def largestActionArea : Option (Nat × Rect) :=
  (p.activeFrame s id).bind fun frame =>
    frame.largestPatch size (fun pt => (p.diagnose s ⟨id,control,pt,expected⟩).isNone)

theorem largestActionArea_spec :
    Rect.LargestSpec size (p.ActionArea s id control expected)
      (p.largestActionArea s id control expected size) :=
  p.largestOnFrame_spec s id control expected size _ (fun frame => frame.largestPatch_spec size _)

end Gamelib.Panel
