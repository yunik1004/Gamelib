import Gamelib.Interaction.Pointer
import Gamelib.Verification.Activation

namespace Gamelib.Panel

/-- The two probes run independently from one game state and focus position. -/
structure InputMismatch (I K P A : Type) where
  key : K
  click : Input Unit P Point2
  keyboard : KeyOutcome I A
  pointer : ClickOutcome I A Unit
  deriving Repr, DecidableEq

variable {I K P A S E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

/-- Both devices must activate the focused widget with the same action.
Focus may move after activation. Two rejected attempts fail this requirement. -/
def InputParity (x : S × I) (key : K) (click : Input Unit P Point2) : Prop :=
  ∃ a target, p.keyOutcome game plan x key = .activate a target ∧
    p.clickOutcome game (fun _ => ()) x.1 click = .activate x.2 a ()

/-- The two activations produce the same game state and ordered signals.
The focus plan restores focus from that game state. -/
theorem InputParity.sameChange {p : Panel I S P A} {game : System S A E}
    {plan : FocusPlan I S K A} {x : S × I} {key : K} {click : Input Unit P Point2}
    (ok : p.InputParity game plan x key click) :
    ∃ a out, plan.activate x.1 x.2 key = some a ∧ p.hit x.1 click.value = some x.2 ∧
      p.binding.resolve x.1 click = some a ∧ game.step x.1 a = some out ∧
      (p.binding.controller game id).step x.1 click = some out ∧
      p.focusStep game plan x key =
        .ok ⟨(out.state,plan.restore x.1 x.2 a out.state),out.signals⟩ := by
  obtain ⟨a,target,hk,hp⟩ := ok
  have k := p.keyOutcome_sound game plan x key
  have c := p.clickOutcome_sound game (fun _ => ()) x.1 click
  rw [hk] at k
  rw [hp] at c
  obtain ⟨_,act,out,step,restore,run⟩ := k
  obtain ⟨hit,resolve,other,step',clicked,_⟩ := c
  have same := Option.some.inj (step'.symm.trans step)
  subst other
  exact ⟨a,out,act,hit,resolve,step,clicked,by rw [restore,run]⟩

/-- A matching click restores the same focus as the key. The two inputs
can replace each other even when later inputs depend on that focus. -/
theorem InputParity.mixedStep_eq {p : Panel I S P A} {game : System S A E}
    {plan : FocusPlan I S K A} {x : S × I} {key : K} {click : Input Unit P Point2}
    (ok : p.InputParity game plan x key click) :
    p.mixedStep game plan x (.key key) = p.mixedStep game plan x (.click click) := by
  obtain ⟨a,out,_,hit,resolve,step,_,run⟩ := ok.sameChange
  have live := (p.focusStep_sound game plan run).1
  have scope : plan.inScope x.1 x.2 := by
    unfold focusStep at run
    dsimp only at run
    split at run
    · contradiction
    · rename_i h
      simp [mem_focusScope] at h
      exact h.2
  rw [mixedStep,run]
  exact ((p.mixedStep_click_iff game plan x click _).mpr
    ⟨x.2,a,out,hit,scope,resolve,step,live,rfl⟩).symm

/-- The same suffix gives the same state, focus and signals or the same rejection. -/
theorem InputParity.replaceKey {p : Panel I S P A} {game : System S A E}
    {plan : FocusPlan I S K A} {x : S × I} {key : K} {click : Input Unit P Point2}
    (ok : p.InputParity game plan x key click)
    {start : I} {ui : System (S × I) (PanelInput K P) E}
    (built : p.mixedController game plan start = .ok ui) (rest : List (PanelInput K P)) :
    ui.runFrom x (.key key :: rest) = ui.runFrom x (.click click :: rest) := by
  unfold mixedController at built
  cases h : p.controller game plan start <;> rw [h] at built
  · contradiction
  · cases built
    simp only [System.runFrom,ok.mixedStep_eq]

variable [DecidableEq A] (pairs : S → I → List (K × Input Unit P Point2))

private def compareInputs (x : S × I) (key : K) (click : Input Unit P Point2) :
    Option (InputMismatch I K P A) :=
  let keyboard := p.keyOutcome game plan x key
  let pointer := p.clickOutcome game (fun _ => ()) x.1 click
  let agree : Bool := match keyboard with
    | .activate a _ => pointer == .activate x.2 a ()
    | _ => false
  if agree then none else some ⟨key,click,keyboard,pointer⟩

private theorem compareInputs_none (x : S × I) (key : K) (click : Input Unit P Point2) :
    p.compareInputs game plan x key click = none ↔ p.InputParity game plan x key click := by
  cases h : p.keyOutcome game plan x key <;> simp [compareInputs,InputParity,h]

/-- Check each key and click pair from the same position in declaration order. -/
def firstInputMismatch (x : S × I) : Option (InputMismatch I K P A) :=
  (pairs x.1 x.2).findSome? fun (k,i) => p.compareInputs game plan x k i

theorem firstInputMismatch_eq_none (x : S × I) :
    p.firstInputMismatch game plan pairs x = none ↔
      ∀ k i, (k,i) ∈ pairs x.1 x.2 → p.InputParity game plan x k i := by
  simp [firstInputMismatch,List.findSome?_eq_none_iff,Prod.forall,compareInputs_none]

theorem firstInputMismatch_spec {x : S × I} {issue : InputMismatch I K P A}
    (found : p.firstInputMismatch game plan pairs x = some issue) :
    issue.keyboard = p.keyOutcome game plan x issue.key ∧
    issue.pointer = p.clickOutcome game (fun _ => ()) x.1 issue.click ∧
    ¬ p.InputParity game plan x issue.key issue.click ∧
    ∃ prior rest, pairs x.1 x.2 = prior ++ (issue.key,issue.click) :: rest ∧
      ∀ k i, (k,i) ∈ prior → p.InputParity game plan x k i := by
  obtain ⟨prior,⟨k,i⟩,rest,eq,fail,passed⟩ := List.findSome?_eq_some_iff.mp found
  have bad := mt (p.compareInputs_none game plan x k i).mpr (by simp [fail])
  simp [compareInputs] at fail
  obtain ⟨_,rfl⟩ := fail
  exact ⟨rfl,rfl,bad,prior,rest,eq,by simpa [Prod.forall,compareInputs_none] using passed⟩

variable [Hashable I] [BEq S] [Hashable S] (start : I) (keys : List K) (limit : Nat)

/-- Find a shortest accepted key sequence reaching a disagreement. The final
key and click are probes and do not count toward the setup length. -/
def diagnoseInputMismatch :
    Except (FocusIssue I) (RouteReport (S × I) K (InputMismatch I K P A)) := do
  let ui ← p.controller game plan start
  return ui.findStateIssue (p.firstInputMismatch game plan pairs) keys limit

variable {start keys limit} {ui : System (S × I) K E}
  {report : RouteReport (S × I) K (InputMismatch I K P A)}

private theorem report_eq (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseInputMismatch game plan pairs start keys limit = .ok report) :
    ui.findStateIssue (p.firstInputMismatch game plan pairs) keys limit = report := by
  unfold diagnoseInputMismatch at checked
  rw [built] at checked
  exact Except.ok.inj checked

theorem diagnoseInputMismatch_found {path : List K} {x : S × I} {issue : InputMismatch I K P A}
    (built : p.controller game plan start = .ok ui)
    (found : p.diagnoseInputMismatch game plan pairs start keys limit =
      .ok (.found path x issue)) :
    ui.endpoint ui.initial path = some x ∧ p.firstInputMismatch game plan pairs x = some issue :=
  ui.findStateIssue_found _ _ _ (p.report_eq game plan pairs built found)

variable [LawfulBEq S]

theorem diagnoseInputMismatch_spec
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseInputMismatch game plan pairs start keys limit = .ok report) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧
      ∃ out, ui.replay path = some out ∧
        ∃ k i, (k,i) ∈ pairs out.state.1 out.state.2 ∧
          ¬ p.InputParity game plan out.state k i) limit report.route := by
  rw [← p.report_eq game plan pairs built checked]
  apply RouteResult.Spec.transfer (ui.findStateIssue_sound _ _ _)
  intro path
  simp [System.Reaches,Option.isSome_iff_ne_none,firstInputMismatch_eq_none]

theorem diagnoseInputMismatch_clear
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseInputMismatch game plan pairs start keys limit = .ok report)
    {path : List K} (bound : report.route.ExcludesThrough limit path.length)
    (allowed : ∀ k ∈ path, k ∈ keys)
    {out : Change (S × I) E} (run : ui.replay path = some out)
    {k : K} {i : Input Unit P Point2} (listed : (k,i) ∈ pairs out.state.1 out.state.2) :
    p.InputParity game plan out.state k i := by
  apply Classical.byContradiction
  intro bad
  exact (p.diagnoseInputMismatch_spec game plan pairs built checked).excludes bound
    (Nat.le_refl _) ⟨allowed,out,run,k,i,listed,bad⟩

end Gamelib.Panel

namespace Gamelib

/-- Search keys in list order, then clicks in representative order. -/
def PanelInput.choices {K P : Type} (keys : List K) (clicks : List (Input Unit P Point2)) :
    List (PanelInput K P) :=
  keys.map .key ++ clicks.map .click

namespace Panel
variable {I S K P A E : Type} {p : Panel I S P A} {game : System S A E}
  {plan : FocusPlan I S K A} {clicks : List (Input Unit P Point2)} {controls : List P}

/-- The full input domain includes every integer viewport position. -/
def MixedAllowed (p : Panel I S P A) (keys : List K) (controls : List P) : PanelInput K P → Prop
  | .key k => k ∈ keys
  | .click i => i.control ∈ controls ∧ p.viewport.contains i.value

variable [DecidableEq I] [DecidableEq K] {start : I} {ui : System (S × I) (PanelInput K P) E}

/-- Preserving the hit widget and binding preserves mixed input replay,
including modal checks and the focus restored by a click. -/
theorem HitCover.mixed (cover : p.HitCover controls clicks)
    (built : p.mixedController game plan start = .ok ui) (keys : List K) :
    ui.InputCover (p.MixedAllowed keys controls) (PanelInput.choices keys clicks) := by
  unfold mixedController at built
  cases h : p.controller game plan start <;> rw [h] at built
  · contradiction
  cases built
  constructor
  · intro i mem
    rcases List.mem_append.mp mem with key | click
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp key
      exact hk
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp click
      exact cover.1 c hc
  · intro i allowed
    cases i with
    | key k =>
      exact ⟨.key k,List.mem_append_left _ (List.mem_map.mpr ⟨k,allowed,rfl⟩),fun _ => rfl⟩
    | click c =>
      obtain ⟨j,mem,same⟩ := cover.2 c allowed.1 allowed.2
      refine ⟨.click j,List.mem_append_right _ (List.mem_map.mpr ⟨j,mem,rfl⟩),?_⟩
      intro x
      change p.mixedStep game plan x (.click j) = p.mixedStep game plan x (.click c)
      apply Option.ext
      intro out
      rw [mixedStep_click_iff,mixedStep_click_iff,(same x.1).1,(same x.1).2]

variable [Hashable I] [BEq S] [Hashable S] [DecidableEq P] [DecidableEq A]
  (pairs : S → I → List (K × Input Unit P Point2))

/-- Search interleaved setups. Pass the panel's pointer representatives for
viewport coverage. The final comparisons still use the exact listed pairs. -/
def diagnoseMixedMismatch (p : Panel I S P A) (game : System S A E)
    (plan : FocusPlan I S K A) (pairs : S → I → List (K × Input Unit P Point2))
    (start : I) (keys : List K) (clicks : List (Input Unit P Point2)) (limit : Nat) :
    Except (FocusIssue I) (RouteReport (S × I) (PanelInput K P) (InputMismatch I K P A)) := do
  let ui ← p.mixedController game plan start
  return ui.findStateIssue (p.firstInputMismatch game plan pairs)
    (PanelInput.choices keys clicks) limit

variable {keys : List K} {limit : Nat}
  {report : RouteReport (S × I) (PanelInput K P) (InputMismatch I K P A)}

private theorem mixed_report_eq
    (built : p.mixedController game plan start = .ok ui)
    (checked : p.diagnoseMixedMismatch game plan pairs start keys clicks limit = .ok report) :
    ui.findStateIssue (p.firstInputMismatch game plan pairs)
      (PanelInput.choices keys clicks) limit = report := by
  unfold diagnoseMixedMismatch at checked
  rw [built] at checked
  exact Except.ok.inj checked

theorem diagnoseMixedMismatch_found {path : List (PanelInput K P)} {x : S × I}
    {issue : InputMismatch I K P A} (built : p.mixedController game plan start = .ok ui)
    (found : p.diagnoseMixedMismatch game plan pairs start keys clicks limit =
      .ok (.found path x issue)) :
    ui.endpoint ui.initial path = some x ∧ p.firstInputMismatch game plan pairs x = some issue :=
  ui.findStateIssue_found _ _ _ (mixed_report_eq pairs built found)

/-- Shortest setups and exclusions cover all allowed mixtures of keys and
in-bounds clicks, including clicks omitted by the representative list. -/
theorem HitCover.diagnoseMixedMismatch_sound [LawfulBEq S]
    (cover : p.HitCover controls clicks) (built : p.mixedController game plan start = .ok ui)
    (checked : p.diagnoseMixedMismatch game plan pairs start keys clicks limit = .ok report) :
    RouteResult.Spec (fun path => (∀ i ∈ path, p.MixedAllowed keys controls i) ∧
      ∃ out, ui.replay path = some out ∧
        ∃ k i, (k,i) ∈ pairs out.state.1 out.state.2 ∧
          ¬ p.InputParity game plan out.state k i) limit report.route := by
  rw [← mixed_report_eq pairs built checked]
  apply RouteResult.Spec.transfer ((cover.mixed built keys).findStateIssue_sound _ _)
  intro path
  simp [Option.isSome_iff_ne_none,firstInputMismatch_eq_none]

end Panel
end Gamelib
