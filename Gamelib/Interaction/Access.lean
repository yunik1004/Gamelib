import Gamelib.Interaction.Interface
import Gamelib.Verification.Flow

namespace Gamelib

structure Target (Id Control Action : Type) where
  widget : Id
  control : Control
  point : Point2
  expected : Action

inductive AccessIssue (Id : Type) where
  | outside | uncovered | disabled
  | blocked (byWidget : Id)
  | unbound | wrongAction
  deriving DecidableEq, Repr

namespace Panel
variable {I S K A : Type} [DecidableEq I] [DecidableEq A] (p : Panel I S K A)

def diagnose (s : S) (target : Target I K A) : Option (AccessIssue I) := do
  if !p.viewport.contains target.point then return .outside
  let some w := p.top s target.point | return .uncovered
  if w.id != target.widget then return .blocked w.id
  if !w.enabled s then return .disabled
  let some action := w.handle target.control target.point | return .unbound
  if action != target.expected then return .wrongAction
  none

def accessible (targets : S → List (Target I K A)) : Check S :=
  ⟨"required controls", fun s => (targets s).all (fun t => (p.diagnose s t).isNone)⟩

/-- Use only live widgets for navigation. A disabled destination cannot serve as a bridge. -/
def focusAudit [DecidableEq K] (s : S) (moves : Transitions I K) (start : I) (exits : List I) :=
  let live := p.focusOrder s
  let usable := moves.filter fun e =>
    live.contains e.source && live.contains e.target &&
    (moves.step e.source e.action).any live.contains
  Transitions.audit usable live start exits

def unnamed (s : S) (name : I → String) :=
  (p.focusOrder s).filter fun i => (name i).trimAscii.isEmpty

/-- A passing probe reaches the requested widget and resolves through the real input binding. -/
theorem diagnose_sound (s : S) (target : Target I K A)
    (pass : p.diagnose s target = none) :
    (p.top s target.point).map Widget.id = some target.widget ∧
    p.binding.resolve s ⟨(),target.control,target.point⟩ = some target.expected := by
  cases h : p.top s target.point with
  | none => simp [diagnose,h] at pass <;> grind
  | some w =>
    cases e : w.enabled s with
    | false => simp [diagnose,h,e] at pass <;> grind
    | true =>
      cases act : w.handle target.control target.point with
      | none => simp [diagnose,h,e,act] at pass <;> grind
      | some a =>
        simp [diagnose,h,e,act] at pass
        all_goals simp [binding,h,e,act,guard] <;> grind

end Panel
end Gamelib
