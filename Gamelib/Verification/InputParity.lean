import Gamelib.Verification.InputParity.Basic
import Gamelib.Interaction.Focus.Mixed
import Gamelib.Verification.Reachability.Cover
import Gamelib.Verification.Reachability.Issues
import Gamelib.Interaction.Pointer.Cover
import Gamelib.Interaction.Pointer.Outcome
import Gamelib.Interaction.Focus.Outcome

namespace Gamelib.Panel

variable {I K P A S E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

/-- A matching click restores the same focus as the key. The two inputs
can replace each other even when later inputs depend on that focus. -/
theorem InputParity.mixedStep_eq {p : Panel I S P A} {game : System S A E}
    {plan : FocusPlan I S K A} {x : S × I} {key : K} {click : Input Unit P Point2}
    (ok : p.InputParity game plan x key click) :
    p.mixedStep game plan x (.key key) = p.mixedStep game plan x (.click click) := by
  obtain ⟨a,out,_,hit,resolve,step,_,run⟩ := ok.sameChange
  have live := (p.focusStep_sound game plan run).1
  obtain ⟨action,target,hk,_⟩ := ok
  have before := ((p.keyOutcome_activate_iff game plan x key action target).mp hk).1
  have scope := ((p.mem_focusScope plan x.1 x.2).mp before).2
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

/-- Keep probes that hit the focused widget, preserving order and duplicates. -/
def focusedHits (x : S × I) :=
  probes.filter fun i => p.hit x.1 i.value == some x.2

variable [DecidableEq A]

/-- Return the first mismatch in key order, breaking ties by probe order.
After the first key matches every hit, each remaining key needs only the first hit.
An empty requirement list skips the position. -/
def firstHitIssue (x : S × I) : Option (HitIssue I K P A) :=
  match confirm x.1 x.2 with
  | [] => none
  | k :: ks =>
    match p.focusedHits probes x with
    | [] => some (.noHit k)
    | i :: rest =>
      match (i :: rest).findSome? (p.compareInputs game plan x k) with
      | some d => some (.mismatch d)
      | none => (ks.findSome? fun next => p.compareInputs game plan x next i).map HitIssue.mismatch

private theorem same_hits (x : S × I) (k : K) (i : Input Unit P Point2)
    (rest : List (Input Unit P Point2))
    (ok : (i :: rest).findSome? (p.compareInputs game plan x k) = none) (next : K) :
    (i :: rest).findSome? (p.compareInputs game plan x next) =
      p.compareInputs game plan x next i := by
  have all := List.findSome?_eq_none_iff.mp ok
  cases first : p.compareInputs game plan x next i with
  | some d => simp [List.findSome?,first]
  | none =>
    apply List.findSome?_eq_none_iff.mpr
    intro j mem
    rw [compareInputs_eq_none]
    obtain ⟨a,t,key,click⟩ := (p.compareInputs_eq_none game plan x k i).mp (all i (by simp))
    obtain ⟨b,u,key',click'⟩ := (p.compareInputs_eq_none game plan x k j).mp (all j mem)
    obtain ⟨c,v,other,same⟩ := (p.compareInputs_eq_none game plan x next i).mp first
    rw [key] at key'
    rw [click] at same
    cases key'
    cases same
    exact ⟨a,v,other,click'⟩

/-- The optimized scan returns the same complete diagnostic as checking every
key against every hit, including duplicates and missing targets. -/
theorem firstHitIssue_eq (x : S × I) :
    p.firstHitIssue game plan confirm probes x =
    if (confirm x.1 x.2).isEmpty then none else
      let hits := p.focusedHits probes x
      if hits.isEmpty then (confirm x.1 x.2).head?.map HitIssue.noHit
      else (confirm x.1 x.2).findSome? fun k =>
        (hits.findSome? (p.compareInputs game plan x k)).map HitIssue.mismatch := by
  unfold firstHitIssue
  cases confirm x.1 x.2 with
  | nil => rfl
  | cons k ks =>
    cases p.focusedHits probes x with
    | nil => rfl
    | cons i rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [List.findSome?_cons (a := k)]
      cases h : (i :: rest).findSome? (p.compareInputs game plan x k) with
      | some d => rfl
      | none =>
        rw [List.map_findSome?]
        simp only [p.same_hits game plan x k i rest h, Function.comp_def]
        <;> rfl

variable {p probes} {controls : List P}

omit [DecidableEq A] in
private theorem HitCover.parity_iff (cover : p.HitCover controls probes) (x : S × I) :
    p.HitParity game plan confirm controls x ↔
    ∀ k ∈ confirm x.1 x.2, p.focusedHits probes x ≠ [] ∧
      ∀ i ∈ p.focusedHits probes x, p.InputParity game plan x k i := by
  have hit : ∀ i, i ∈ p.focusedHits probes x ↔ i ∈ probes ∧ p.hit x.1 i.value = some x.2 :=
    fun i => by simp [focusedHits]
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
  · simp [firstHitIssue_eq,skip]
  by_cases empty : p.focusedHits probes x = []
  · simp [firstHitIssue_eq,empty,skip,← List.eq_nil_iff_forall_not_mem]
  · simp [firstHitIssue_eq,empty,skip,List.findSome?_eq_none_iff,compareInputs_eq_none]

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
  rw [firstHitIssue_eq] at found
  split at found
  · contradiction
  dsimp only at found
  split at found
  · rename_i empty
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp found
    refine ⟨hk,?_⟩
    intro i key inside hit
    obtain ⟨j,mem,same⟩ := cover.2 i key inside
    have hj : j ∈ p.focusedHits probes x := by simp [focusedHits,mem,(same x.1).1,hit]
    simp at empty
    simp [empty] at hj
  · obtain ⟨prior,k,rest,keys,fail,_⟩ := List.findSome?_eq_some_iff.mp found
    obtain ⟨d,err,rfl⟩ := Option.map_eq_some_iff.mp fail
    obtain ⟨before,i,after,inputs,ne,_⟩ := List.findSome?_eq_some_iff.mp err
    have hi : i ∈ p.focusedHits probes x := by rw [inputs]; simp
    simp [focusedHits] at hi
    obtain ⟨bad,rfl⟩ := (p.compareInputs_eq_some_iff game plan x k i d).mp ne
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
