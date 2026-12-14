import Gamelib.Space.Clearance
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

namespace Gamelib.Panel
variable {I S K A : Type} [DecidableEq I]

private def seek (s : S) (id : I) (size : Point2) (view : Rect) (covered : List Rect) :
    List (Widget I S K A) → Option Rect
  | [] => none
  | w::ws =>
    if w.id = id then
      if w.visible s && w.enabled s && view.fits w.frame then w.frame.findSpace covered size
      else none
    else seek s id size view (if w.visible s then w.frame :: covered else covered) ws

/-- Find an exposed rectangle on a visible enabled widget. Disabled overlays block input. -/
def exposed (p : Panel I S K A) (s : S) (id : I) (size : Point2) : Option Rect :=
  if p.valid then seek s id size p.viewport [] p.widgets.reverse else none

private theorem seek_sound (s : S) (id : I) (size pt : Point2) (view : Rect)
    (covered : List Rect) (ws : List (Widget I S K A)) (r : Rect)
    (found : seek s id size view covered ws = some r) (inside : r.contains pt) :
    view.contains pt ∧ (∀ b ∈ covered, b.contains pt = false) ∧
    ((ws.find? fun w => w.visible s && w.frame.contains pt).map
      fun w => (w.id,w.enabled s)) = some (id,true) := by
  induction ws generalizing covered with
  | nil => simp [seek] at found
  | cons w ws ih =>
    rw [seek] at found
    split at found
    · rename_i eq
      split at found
      · rename_i active
        simp only [Bool.and_eq_true] at active
        have free := (Rect.findSpace_sound found).2.2
        simp only [Rect.clear,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at free
        have hit := Rect.contained free.1 inside
        refine ⟨Rect.contained active.2 hit,?_,by simp [active.1.1,hit,eq,active.1.2]⟩
        intro b hb
        apply Bool.eq_false_iff.mpr
        exact fun h => Bool.eq_false_iff.mp (free.2 b hb) (Rect.shared inside h)
      · contradiction
    · obtain ⟨viewOK,free,hit⟩ := ih _ found
      cases vis : w.visible s with
      | false => exact ⟨viewOK,by simpa [vis] using free,by simpa [vis] using hit⟩
      | true =>
        simp [vis] at free
        exact ⟨viewOK,free.2,by simpa [vis,free.1] using hit⟩

theorem exposed_sound {p : Panel I S K A} {s : S} {id : I} {size pt : Point2} {r : Rect}
    (found : p.exposed s id size = some r) (inside : r.contains pt) :
    ((p.top s pt).map fun w => (w.id,w.enabled s)) = some (id,true) := by
  unfold exposed at found
  split at found
  · obtain ⟨view,_,hit⟩ := seek_sound s id size pt p.viewport [] p.widgets.reverse r found inside
    simpa [top,view,List.findRev?_eq_find?_reverse] using hit
  · contradiction

end Gamelib.Panel
