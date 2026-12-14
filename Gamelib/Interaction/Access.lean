import Gamelib.Space.Clearance
import Gamelib.Interaction.Interface
import Gamelib.Verification.Flow
import Gamelib.Verification.Reachability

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

variable [DecidableEq A] (p : Panel I S K A)

theorem diagnose_iff (s : S) (target : Target I K A) :
    p.diagnose s target = none ↔
      (p.top s target.point).map Widget.id = some target.widget ∧
      p.binding.resolve s ⟨(),target.control,target.point⟩ = some target.expected := by
  refine ⟨p.diagnose_sound s target,?_⟩
  rintro ⟨hit,resolved⟩
  have inside : p.viewport.contains target.point := by
    by_cases outside : p.viewport.contains target.point
    · exact outside
    simp [top,outside] at hit
  cases h : p.top s target.point with
  | none => simp [h] at hit
  | some w =>
    simp [h] at hit
    cases e : w.enabled s with
    | false => simp [binding,h,e,guard,failure] at resolved
    | true =>
      simp [binding,h,e,guard,failure] at resolved
      simp [diagnose,inside,h,e,hit,resolved]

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

theorem actionArea_spec :
    match p.actionArea s id control expected size with
    | some area => p.ActionArea s id control expected size area
    | none => ∀ area, ¬ p.ActionArea s id control expected size area := by
  unfold actionArea activeFrame
  cases valid : p.valid with
  | false => simp [guard,failure,ActionArea,valid]
  | true =>
    cases h : p.widgets.find? fun w => w.id == id with
    | none => simp [guard,failure,ActionArea,valid,h]
    | some w =>
      by_cases live : w.visible s ∧ w.enabled s
      · have spec := w.frame.findPatch_spec size
          (fun pt => (p.diagnose s ⟨id,control,pt,expected⟩).isNone)
        simp [guard,failure,live.1,live.2]
        cases found : w.frame.findPatch size
            (fun pt => (p.diagnose s ⟨id,control,pt,expected⟩).isNone) <;> rw [found] at spec <;>
          simpa [ActionArea,valid,h,live.1,live.2,Rect.Patch,diagnose_iff] using spec
      · simp [guard,failure,ActionArea,valid,h,live]
        exact fun _ v e => (live ⟨v,e⟩).elim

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

namespace Gamelib

/-- A pointer target and the required effect of activating it in the current state. -/
structure ActionProbe (I K A S E : Type) where
  widget : I
  control : K
  expected : A
  size : Point2
  accepts : Change S E → Bool := fun _ => true

inductive ActionIssue (S E : Type) where
  | noArea
  | rejected (area : Rect)
  | unexpected (area : Rect) (actual : Change S E)
  deriving Repr

namespace Panel
variable {I K A S E : Type} [DecidableEq I] [DecidableEq A]
  (p : Panel I S K A) (game : System S A E) (s : S) (q : ActionProbe I K A S E)

/-- Run the game step once after establishing that every point sends the same action. -/
def checkAction : Except (ActionIssue S E) (Rect × Change S E) :=
  match p.actionArea s q.widget q.control q.expected q.size with
  | none => .error .noArea
  | some area =>
    match game.step s q.expected with
    | none => .error (.rejected area)
    | some out =>
      if q.accepts out then .ok (area,out) else .error (.unexpected area out)

omit [DecidableEq A] in
theorem actionArea_step {area : Rect}
    (valid : p.ActionArea s q.widget q.control q.expected q.size area)
    {pt : Point2} (inside : area.contains pt) :
    (p.binding.controller game id).step s ⟨(),q.control,pt⟩ = game.step s q.expected := by
  obtain ⟨_,_,_,_,_,_,_,_,pass⟩ := valid
  exact congrArg (fun r => Option.bind r (game.step s)) (pass pt inside).2

theorem checkAction_spec :
    let valid := p.ActionArea s q.widget q.control q.expected q.size
    let runs := fun (area : Rect) (out : Option (Change S E)) =>
      game.step s q.expected = out ∧ ∀ pt, area.contains pt →
        (p.binding.controller game id).step s ⟨(),q.control,pt⟩ = out
    match p.checkAction game s q with
    | .error .noArea => ∀ area, ¬ valid area
    | .error (.rejected area) => valid area ∧ runs area none
    | .error (.unexpected area out) => valid area ∧ runs area (some out) ∧ q.accepts out = false
    | .ok (area,out) => valid area ∧ runs area (some out) ∧ q.accepts out := by
  have spec := p.actionArea_spec s q.widget q.control q.expected q.size
  unfold checkAction
  dsimp only
  cases h : p.actionArea s q.widget q.control q.expected q.size <;> rw [h] at spec
  · exact spec
  have replay := fun pt inside => p.actionArea_step game s q spec (pt := pt) inside
  cases step : game.step s q.expected <;> simp only [step] at replay
  · exact ⟨spec,rfl,replay⟩
  · rename_i out
    dsimp only
    by_cases ok : q.accepts out
    · rw [ite_eq_left ok]; exact ⟨spec,⟨rfl,replay⟩,ok⟩
    · rw [ite_eq_right ok]; exact ⟨spec,⟨rfl,replay⟩,by simpa using ok⟩

def ActionWorks : Prop :=
  (∃ area, p.ActionArea s q.widget q.control q.expected q.size area) ∧
  ∃ out, game.step s q.expected = some out ∧ q.accepts out

variable (probes : S → List (ActionProbe I K A S E))

/-- Report the first failing requirement in the supplied order. -/
def firstActionIssue : Option (ActionProbe I K A S E × ActionIssue S E) :=
  (probes s).findSome? fun test =>
    match p.checkAction game s test with
    | .error reason => some (test,reason)
    | .ok _ => none

theorem firstActionIssue_none_iff :
    p.firstActionIssue game s probes = none ↔ ∀ test ∈ probes s, p.ActionWorks game s test := by
  rw [firstActionIssue,List.findSome?_eq_none_iff]
  apply forall_congr'
  intro test
  apply forall_congr'
  intro _
  have spec := p.checkAction_spec game s test
  cases h : p.checkAction game s test <;> rw [h] at spec
  · rename_i err
    cases err with
    | noArea => simp [ActionWorks,spec]
    | rejected area => simp [ActionWorks,spec.2.1]
    | unexpected area out => simp [ActionWorks,spec.2.1.1,spec.2.2]
  · rename_i pair
    obtain ⟨area,out⟩ := pair
    exact iff_of_true rfl ⟨⟨area,spec.1⟩,out,spec.2.1.1,spec.2.2⟩

theorem firstActionIssue_some {test : ActionProbe I K A S E} {reason : ActionIssue S E}
    (hit : p.firstActionIssue game s probes = some (test,reason)) :
    ∃ before after, probes s = before ++ test :: after ∧
      (∀ earlier ∈ before, p.ActionWorks game s earlier) ∧
      p.checkAction game s test = .error reason := by
  obtain ⟨before,t,after,eq,fail,prior⟩ := List.findSome?_eq_some_iff.mp hit
  cases h : p.checkAction game s t with
  | ok => simp [h] at fail
  | error err =>
    simp [h] at fail
    obtain ⟨rfl,rfl⟩ := fail
    refine ⟨before,after,eq,?_,h⟩
    apply (p.firstActionIssue_none_iff game s (fun _ => before)).mp
    exact List.findSome?_eq_none_iff.mpr prior

variable [DecidableEq S] [Hashable S] [DecidableEq K]

/-- Find a shortest pointer replay to a state with a failing requirement.
The returned path stops before the probe itself. -/
def findActionIssue (inputs : List (Input Unit K Point2)) (limit : Nat) :=
  (p.binding.controller game id).findRoute inputs limit
    (fun state => (p.firstActionIssue game state probes).isSome)

theorem findActionIssue_sound (inputs : List (Input Unit K Point2)) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ i ∈ path, i ∈ inputs) ∧
      ∃ out, (p.binding.controller game id).replay path = some out ∧
        ∃ test ∈ probes out.state, ¬ p.ActionWorks game out.state test)
      limit (p.findActionIssue game probes inputs limit) := by
  apply RouteResult.Spec.transfer ((p.binding.controller game id).findRoute_sound rfl)
  intro path
  simp [System.Reaches,Option.isSome_iff_ne_none,firstActionIssue_none_iff]

end Panel
end Gamelib
