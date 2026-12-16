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

namespace Gamelib.Panel

/-- A required confirmation has no exposed target, or a hit disagrees with the key. -/
inductive HitIssue (I K P A : Type) where
  | noHit (key : K)
  | mismatch (issue : InputMismatch I K P A)
  deriving Repr, DecidableEq

variable {I S K P A E : Type} (p : Panel I S P A) (game : System S A E)

/-- Successful click outcomes depend only on the hit, binding and game step. -/
theorem clickOutcome_activate_iff {R : Type} (observe : Change S E → R)
    (s : S) (i : Input Unit P Point2) (w : I) (a : A) (r : R) :
    p.clickOutcome game observe s i = .activate w a r ↔
      p.hit s i.value = some w ∧ p.binding.resolve s i = some a ∧
      ∃ out, game.step s a = some out ∧ observe out = r := by
  cases top : p.top s i.value with
  | none => simp [clickOutcome,hit,top]
  | some widget =>
    cases enabled : widget.enabled s with
    | false => simp [clickOutcome,hit,top,enabled,guard,failure]
    | true =>
      cases action : widget.handle i.control i.value with
      | none => simp [clickOutcome,hit,binding,top,enabled,guard,action]
      | some b =>
        cases step : game.step s b <;>
          simp [clickOutcome,hit,binding,top,enabled,guard,action,step] <;> grind

variable [DecidableEq I] [DecidableEq K] (plan : FocusPlan I S K A)
  (confirm : S → I → List K) (probes : List (Input Unit P Point2))

/-- Each required key must have a target. Every allowed click that hits the
focused widget must activate the same action as that key. -/
def HitParity (controls : List P) (x : S × I) : Prop :=
  ∀ k ∈ confirm x.1 x.2,
    (∃ i : Input Unit P Point2, i.control ∈ controls ∧ p.viewport.contains i.value ∧
      p.hit x.1 i.value = some x.2) ∧
    ∀ i : Input Unit P Point2, i.control ∈ controls → p.viewport.contains i.value →
      p.hit x.1 i.value = some x.2 → p.InputParity game plan x k i

private def hitsAt (x : S × I) :=
  probes.filter fun i => p.hit x.1 i.value == some x.2

variable [DecidableEq A]

/-- Check required keys in order, then the exposed clicks in probe order for
each key. An empty requirement list skips this position. -/
def firstHitIssue (x : S × I) : Option (HitIssue I K P A) :=
  if (confirm x.1 x.2).isEmpty then none else
  let hits := p.hitsAt probes x
  if hits.isEmpty then (confirm x.1 x.2).head?.map HitIssue.noHit
  else (confirm x.1 x.2).findSome? fun k =>
    (hits.findSome? (p.compareInputs game plan x k)).map HitIssue.mismatch

variable {p probes} {controls : List P}

omit [DecidableEq A] in
private theorem HitCover.parity_iff (cover : p.HitCover controls probes) (x : S × I) :
    p.HitParity game plan confirm controls x ↔
    ∀ k ∈ confirm x.1 x.2, p.hitsAt probes x ≠ [] ∧
      ∀ i ∈ p.hitsAt probes x, p.InputParity game plan x k i := by
  have hit : ∀ i, i ∈ p.hitsAt probes x ↔ i ∈ probes ∧ p.hit x.1 i.value = some x.2 :=
    fun i => by simp [hitsAt]
  constructor
  · intro h k mem
    obtain ⟨⟨i,key,inside,active⟩,all⟩ := h k mem
    obtain ⟨j,hj,same⟩ := cover.2 i key inside
    refine ⟨List.ne_nil_of_mem ((hit j).mpr ⟨hj,(same x.1).1.trans active⟩),?_⟩
    intro c hc
    obtain ⟨hp,live⟩ := (hit c).mp hc
    exact all c (cover.1 c hp).1 (cover.1 c hp).2 live
  · intro h k mem
    obtain ⟨nonempty,all⟩ := h k mem
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨hp,live⟩ := (hit i).mp hi
    refine ⟨⟨i,(cover.1 i hp).1,(cover.1 i hp).2,live⟩,?_⟩
    intro c key inside active
    obtain ⟨j,hj,same⟩ := cover.2 c key inside
    obtain ⟨a,target,keyOk,clickOk⟩ := all j ((hit j).mpr ⟨hj,(same x.1).1.trans active⟩)
    refine ⟨a,target,keyOk,?_⟩
    rwa [clickOutcome_activate_iff,(same x.1).1,(same x.1).2,← clickOutcome_activate_iff] at clickOk

theorem HitCover.firstHitIssue_eq_none (cover : p.HitCover controls probes) (x : S × I) :
    p.firstHitIssue game plan confirm probes x = none ↔
      p.HitParity game plan confirm controls x := by
  rw [cover.parity_iff game plan confirm x]
  by_cases skip : confirm x.1 x.2 = []
  · simp [firstHitIssue,skip]
  by_cases empty : p.hitsAt probes x = []
  · simp [firstHitIssue,empty,skip,← List.eq_nil_iff_forall_not_mem]
  · simp [firstHitIssue,empty,skip,List.findSome?_eq_none_iff,compareInputs_none]

/-- A reported mismatch names a real hit and the two responses. A missing
target means that no allowed click can hit the focused widget. -/
theorem HitCover.firstHitIssue_sound (cover : p.HitCover controls probes)
    {x : S × I} {issue : HitIssue I K P A}
    (found : p.firstHitIssue game plan confirm probes x = some issue) :
    match issue with
    | .noHit k => (confirm x.1 x.2).head? = some k ∧
        ∀ i : Input Unit P Point2, i.control ∈ controls → p.viewport.contains i.value →
          p.hit x.1 i.value ≠ some x.2
    | .mismatch d => d.key ∈ confirm x.1 x.2 ∧ d.click.control ∈ controls ∧
        p.viewport.contains d.click.value ∧ p.hit x.1 d.click.value = some x.2 ∧
        d.keyboard = p.keyOutcome game plan x d.key ∧
        d.pointer = p.clickOutcome game (fun _ => ()) x.1 d.click ∧
        ¬ p.InputParity game plan x d.key d.click := by
  unfold firstHitIssue at found
  split at found
  · contradiction
  dsimp only at found
  split at found
  · rename_i empty
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp found
    refine ⟨hk,?_⟩
    intro i key inside hit
    obtain ⟨j,mem,same⟩ := cover.2 i key inside
    have hj : j ∈ p.hitsAt probes x := by simp [hitsAt,mem,(same x.1).1,hit]
    simp at empty
    simp [empty] at hj
  · obtain ⟨prior,k,rest,keys,fail,_⟩ := List.findSome?_eq_some_iff.mp found
    obtain ⟨d,err,rfl⟩ := Option.map_eq_some_iff.mp fail
    obtain ⟨before,i,after,inputs,ne,_⟩ := List.findSome?_eq_some_iff.mp err
    have hi : i ∈ p.hitsAt probes x := by rw [inputs]; simp
    simp [hitsAt] at hi
    have bad := mt (p.compareInputs_none game plan x k i).mpr (by simp [ne])
    simp [compareInputs] at ne
    obtain ⟨_,rfl⟩ := ne
    exact ⟨by simp [keys],(cover.1 i hi.1).1,(cover.1 i hi.1).2,hi.2,rfl,rfl,bad⟩

variable [Hashable I] [BEq S] [LawfulBEq S] [Hashable S] [DecidableEq P]
  {start : I} {ui : System (S × I) (PanelInput K P) E}
  {setupControls : List P} {clicks : List (Input Unit P Point2)}

/-- Search all mixed setups for a failure anywhere on the exposed widget.
Setup clicks and confirmation clicks may use different controls. -/
theorem HitCover.findHitIssue_sound (cover : p.HitCover controls probes)
    (setup : p.HitCover setupControls clicks) (built : p.mixedController game plan start = .ok ui)
    (keys : List K) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ i ∈ path, p.MixedAllowed keys setupControls i) ∧
      ∃ out, ui.replay path = some out ∧ ¬ p.HitParity game plan confirm controls out.state)
      limit (ui.findStateIssue (p.firstHitIssue game plan confirm probes)
        (PanelInput.choices keys clicks) limit).route := by
  apply RouteResult.Spec.transfer ((setup.mixed built keys).findStateIssue_sound _ _)
  intro path
  simp [Option.isSome_iff_ne_none,cover.firstHitIssue_eq_none]

end Gamelib.Panel
