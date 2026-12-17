import Gamelib.Core.Foundation.Checks
import Gamelib.Interaction.Interface
import Gamelib.Simulation.Dynamics.Basic
import Gamelib.Space.Transitions

/-! Check keyboard focus, activation and required keys on a panel. -/

namespace Gamelib

/-- Focus movement takes priority over activation. The restore function receives
the prior state, focused widget, accepted action and resulting game state. -/
structure FocusPlan (I S K A : Type) where
  moves : S → Transitions I K
  activate : S → I → K → Option A
  inScope : S → I → Bool := fun _ _ => true
  restore : S → I → A → S → I := fun _ id _ _ => id

inductive FocusIssue (I : Type) where
  | invalidPanel
  | unavailable (id : I)
  | blockedMove (id : I)
  | unbound
  | rejected
  | lostFocus (id : I)
  deriving DecidableEq, Repr

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

/-- Limit keyboard focus to a modal region without hiding background widgets. -/
def focusScope (s : S) := (p.focusOrder s).filter (plan.inScope s)

omit [DecidableEq I] [DecidableEq K] in
theorem mem_focusScope (s : S) (i : I) :
    i ∈ p.focusScope plan s ↔ i ∈ p.focusOrder s ∧ plan.inScope s i = true :=
  List.mem_filter

/-- Apply one key. A disabled destination still consumes the first matching move. -/
def focusStep (current : S × I) (key : K) : Except (FocusIssue I) (Change (S × I) E) :=
  let s := current.1
  let id := current.2
  let live := p.focusScope plan s
  if !live.contains id then .error (.unavailable id)
  else match (plan.moves s).step id key with
    | some target =>
      if live.contains target then .ok ⟨(s,target),[]⟩ else .error (.blockedMove target)
    | none =>
      match plan.activate s id key with
      | none => .error .unbound
      | some a =>
        match game.step s a with
        | none => .error .rejected
        | some out =>
          let target := plan.restore s id a out.state
          if (p.focusScope plan out.state).contains target then .ok ⟨(out.state,target),out.signals⟩
          else .error (.lostFocus target)

/-- Build an input system for replay and search. Invalid keys have no transition.
Use focusStep at the failing state to distinguish the causes. -/
def controller (start : I) : Except (FocusIssue I) (System (S × I) K E) :=
  if !p.valid then .error .invalidPanel
  else if (p.focusScope plan game.initial).contains start then
    .ok ⟨(game.initial,start),fun s k => (p.focusStep game plan s k).toOption⟩
  else .error (.unavailable start)

/-- A controller starts at a live widget on a valid panel. Its transitions discard
the error details from rejected presses. -/
theorem controller_eq_ok_iff {initial : I} {ui : System (S × I) K E} :
    p.controller game plan initial = .ok ui ↔
      p.valid = true ∧ initial ∈ p.focusScope plan game.initial ∧
      ui = ⟨(game.initial,initial),fun s k => (p.focusStep game plan s k).toOption⟩ := by
  unfold controller
  cases p.valid <;> by_cases live : initial ∈ p.focusScope plan game.initial <;>
    simp [live, eq_comm]

theorem controller_initial {initial : I} {ui : System (S × I) K E}
    (built : p.controller game plan initial = .ok ui) :
    ui.initial = (game.initial,initial) := by
  rw [((p.controller_eq_ok_iff game plan).mp built).2.2]

theorem controller_step {initial : I} {ui : System (S × I) K E}
    (built : p.controller game plan initial = .ok ui) (x : S × I) (k : K) :
    ui.step x k = (p.focusStep game plan x k).toOption := by
  rw [((p.controller_eq_ok_iff game plan).mp built).2.2]

theorem focusStep_sound {current : S × I} {key : K} {out : Change (S × I) E}
    (h : p.focusStep game plan current key = .ok out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ((out.state.1 = current.1 ∧ out.signals = []) ∨
      ∃ a, game.step current.1 a = some ⟨out.state.1,out.signals⟩) := by
  unfold focusStep at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · split at h
    · rename_i live
      cases h
      exact ⟨List.contains_iff_mem.mp live,.inl ⟨rfl,rfl⟩⟩
    · contradiction
  · split at h
    · contradiction
    split at h
    · contradiction
    · rename_i accepted
      split at h
      · rename_i live
        cases h
        exact ⟨List.contains_iff_mem.mp live,.inr ⟨_,accepted⟩⟩
      · contradiction

/-- Check the keys required at this focus, including the resulting focus after activation. -/
def requiredKeys (keys : S → I → List K) : Check (S × I) :=
  ⟨"required focus keys",fun x =>
    (keys x.1 x.2).all fun k => (p.focusStep game plan x k).toOption.isSome⟩

theorem requiredKeys_iff (keys : S → I → List K) (x : S × I) :
    (p.requiredKeys game plan keys).test x = true ↔
      ∀ k ∈ keys x.1 x.2, ∃ out, p.focusStep game plan x k = .ok out := by
  simp only [requiredKeys,List.all_eq_true]
  apply forall_congr'
  intro k
  cases p.focusStep game plan x k <;> simp [Except.toOption]

/-- Check the required keys in list order at a single focus position.
Return the first failing key and the exact error from `focusStep`. -/
def firstKeyIssue (keys : S → I → List K) (x : S × I) : Option (K × FocusIssue I) :=
  (keys x.1 x.2).findSome? fun k =>
    match p.focusStep game plan x k with
    | .ok _ => none
    | .error why => some (k,why)

theorem firstKeyIssue_eq_none (keys : S → I → List K) (x : S × I) :
    p.firstKeyIssue game plan keys x = none ↔ (p.requiredKeys game plan keys).test x := by
  rw [firstKeyIssue,List.findSome?_eq_none_iff,requiredKeys_iff]
  apply forall_congr'
  intro k
  cases p.focusStep game plan x k <;> simp

/-- All earlier requirements on this screen succeed from the same focus.
Checking a key does not change the starting position for later checks. -/
theorem firstKeyIssue_spec {keys : S → I → List K} {x : S × I} {k : K} {why : FocusIssue I}
    (hit : p.firstKeyIssue game plan keys x = some (k,why)) :
    p.focusStep game plan x k = .error why ∧
      ∃ prior rest, keys x.1 x.2 = prior ++ k :: rest ∧
        ∀ b ∈ prior, ∃ out, p.focusStep game plan x b = .ok out := by
  obtain ⟨prior,b,rest,eq,fail,passed⟩ := List.findSome?_eq_some_iff.mp hit
  cases step : p.focusStep game plan x b <;> simp [step] at fail
  obtain ⟨rfl,rfl⟩ := fail
  refine ⟨step,prior,rest,eq,?_⟩
  intro c mem
  have ok := passed c mem
  cases run : p.focusStep game plan x c <;> simp [run] at ok ⊢

/-- A controller update that keeps the opening focus and every successful
key step preserves the final state, focus and signals of successful recordings. -/
theorem controller_replay_of_step (next : FocusPlan I S K A)
    (same : p.focusScope next game.initial = p.focusScope plan game.initial)
    (preserve : ∀ current key out, p.focusStep game plan current key = .ok out →
      p.focusStep game next current key = .ok out)
    {start : I} {ui : System (S × I) K E} (built : p.controller game plan start = .ok ui) :
    ∃ updated, p.controller game next start = .ok updated ∧
      ∀ keys out, ui.replay keys = some out → updated.replay keys = some out := by
  unfold controller at built ⊢
  rw [same]
  split at built
  · contradiction
  rename_i valid
  simp only [valid,Bool.false_eq_true,↓reduceIte]
  split at built
  · rename_i live
    simp only [live,↓reduceIte]
    cases built
    refine ⟨_,rfl,fun keys out run => System.runFrom_of_step _ _ ?_ run⟩
    intro s k c hit
    change (p.focusStep game plan s k).toOption = some c at hit
    cases h : p.focusStep game plan s k with
    | error => simp [h,Except.toOption] at hit
    | ok change =>
      simp [h,Except.toOption] at hit
      subst c
      exact congrArg Except.toOption (preserve s k _ h)
  · contradiction

end Panel
end Gamelib
