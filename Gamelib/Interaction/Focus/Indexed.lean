import Gamelib.Core.Grouping.Memo
import Gamelib.Interaction.Focus.Outcome
import Gamelib.Interaction.Focus.Replay
import Std.Data.HashSet

/-! Reuse a screen's live widgets and movement bindings across focus probes. -/

namespace Gamelib.Panel

/-- A snapshot for one game state. Each query starts from that state.
Prepare a new snapshot when the state, panel or controls change. -/
structure FocusIndex (I S K A E : Type) where
  private mk ::
  private resolve : I → K → Except (FocusIssue I) (Option A × Change (S × I) E)

variable {I S P K A E R : Type}

namespace FocusIndex

variable (idx : FocusIndex I S K A E)

/-- Apply one key and return the resulting game state, focus and ordered signals. -/
def step (i : I) (k : K) : Except (FocusIssue I) (Change (S × I) E) :=
  (idx.resolve i k).map Prod.snd

/-- Observe the action and its change only after activation and restoration succeed. -/
def keyOutcomeBy (observe : A → Change S E → R) (i : I) (k : K) : KeyOutcome I R :=
  match idx.resolve i k with
  | .error issue => .error issue
  | .ok (none,out) => .move out.state.2
  | .ok (some action,out) => .activate (observe action ⟨out.state.1,out.signals⟩) out.state.2

/-- Distinguish movement, activation and failure for one key. -/
def keyOutcome (i : I) (k : K) : KeyOutcome I A :=
  idx.keyOutcomeBy (fun a _ => a) i k

end FocusIndex

variable [DecidableEq I] [DecidableEq K] [Hashable I] [Hashable K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A) (s : S)

/-- Index the current focus scope and the first movement for each widget and key.
Bind the result once per screen. A blocked movement still consumes its key.
After activation, check restoration against the resulting state's scope. -/
@[noinline] def prepareFocus : FocusIndex I S K A E :=
  let live := Std.HashSet.ofList (p.focusScope plan s)
  let targets := firstByKey (fun e => (e.source,e.action)) Edge.target (plan.moves s)
  ⟨fun i k => do
    if !live.contains i then throw (.unavailable i)
    if let some j := targets[(i,k)]? then
      if live.contains j then return (none,⟨(s,j),[]⟩)
      throw (.blockedMove j)
    let some a := plan.activate s i k | throw .unbound
    let some out := game.step s a | throw .rejected
    let j := plan.restore s i a out.state
    if !(p.focusScope plan out.state).contains j then throw (.lostFocus j)
    return (some a,⟨(out.state,j),out.signals⟩)⟩

private theorem prepared (observe : A → Change S E → R) (i : I) (k : K) :
    (p.prepareFocus game plan s).step i k = p.focusStep game plan (s,i) k ∧
    (p.prepareFocus game plan s).keyOutcomeBy observe i k =
      p.keyOutcomeBy game plan observe (s,i) k ∧
    ∀ out, (p.prepareFocus game plan s).resolve i k = .ok (none,out) → out.state.1 = s := by
  have lookup : (firstByKey (fun e => (e.source,e.action)) Edge.target (plan.moves s))[(i,k)]? =
      (plan.moves s).step i k := by rw [firstByKey_eq]; rfl
  simp only [FocusIndex.step,FocusIndex.keyOutcomeBy,prepareFocus,keyOutcomeBy,focusStep,
    lookup,Std.HashSet.contains_ofList]
  by_cases live : i ∈ p.focusScope plan s
  · cases move : (plan.moves s).step i k with
    | some j =>
      by_cases active : j ∈ p.focusScope plan s <;> simp [live,active] <;> exact ⟨rfl,rfl,fun _ h => by cases h <;> rfl⟩
    | none =>
      cases act : plan.activate s i k with
      | none => simp [live] <;> exact ⟨rfl,rfl⟩
      | some a =>
        cases run : game.step s a with
        | none => simp [live,run] <;> exact ⟨rfl,rfl⟩
        | some out =>
          by_cases restored : plan.restore s i a out.state ∈ p.focusScope plan out.state <;>
            simp [live,run,restored] <;> exact ⟨rfl,rfl,fun _ h => by cases h <;> rfl⟩
  · simp [live] <;> exact ⟨rfl,rfl,fun _ h => by cases h <;> rfl⟩

@[simp] theorem prepareFocus_step (i : I) (k : K) :
    (p.prepareFocus game plan s).step i k = p.focusStep game plan (s,i) k :=
  (p.prepared game plan s (fun a _ => a) i k).1

@[simp] theorem prepareFocus_keyOutcomeBy (observe : A → Change S E → R) (i : I) (k : K) :
    (p.prepareFocus game plan s).keyOutcomeBy observe i k =
      p.keyOutcomeBy game plan observe (s,i) k :=
  (p.prepared game plan s observe i k).2.1

@[simp] theorem prepareFocus_keyOutcome (i : I) (k : K) :
    (p.prepareFocus game plan s).keyOutcome i k = p.keyOutcome game plan (s,i) k :=
  p.prepareFocus_keyOutcomeBy game plan s (fun a _ => a) i k

/-- Resolve one key and return the reusable index along with the change.
A move keeps the index. Activation invalidates it, even without signals. -/
def FocusIndex.advance (screen : FocusIndex I S K A E) (i : I) (k : K) :
    Except (FocusIssue I) (Option (FocusIndex I S K A E) × Change (S × I) E) :=
  match screen.resolve i k with
  | .error issue => .error issue
  | .ok (action,out) => .ok (if action.isSome then none else some screen,out)

/-- A retained index belongs to the resulting game state. -/
theorem prepareFocus_advance (i : I) (k : K) :
    match (p.prepareFocus game plan s).advance i k with
    | .error issue => p.focusStep game plan (s,i) k = .error issue
    | .ok (next,out) => p.focusStep game plan (s,i) k = .ok out ∧
        (next = none ∨ next = some (p.prepareFocus game plan out.state.1)) := by
  rw [← prepareFocus_step]
  unfold FocusIndex.advance FocusIndex.step
  cases h : (p.prepareFocus game plan s).resolve i k with
  | error => rfl
  | ok pair =>
    obtain ⟨action,out⟩ := pair
    cases action with
    | some => exact ⟨rfl,.inl rfl⟩
    | none =>
      have eq := (p.prepared game plan s (fun a _ => a) i k).2.2 out h
      exact ⟨rfl,.inr (by rw [eq]; rfl)⟩

private def screenFor (state : S) : Option (FocusIndex I S K A E) → FocusIndex I S K A E
  | some ready => ready
  | none => p.prepareFocus game plan state

private def replayCached (index : Nat) (current : S × I) (rev : List E)
    (cache : Option (FocusIndex I S K A E)) :
    List K → Except (FocusFailure I S K E) (Change (S × I) E)
  | [] => .ok ⟨current,rev.reverse⟩
  | k :: keys =>
    let screen := p.screenFor game plan current.1 cache
    match screen.advance current.2 k with
    | .error issue => .error ⟨index,k,⟨current,rev.reverse⟩,issue⟩
    | .ok (next,out) =>
      replayCached (index+1) out.state (out.signals.reverseAux rev) next keys

/-- Replay keys from an arbitrary state and focus. Reuse the screen index
across moves. After any activation, even a silent one, prepare the resulting
screen on the next input. No equality test on game states is required. -/
def replayFocusIndexed (start : S × I) (keys : List K) :=
  p.replayCached game plan 0 start [] none keys

private theorem replayCached_eq (index : Nat) (current : S × I) (rev : List E)
    (cache : Option (FocusIndex I S K A E)) (keys : List K)
    (valid : cache = none ∨ cache = some (p.prepareFocus game plan current.1)) :
    p.replayCached game plan index current rev cache keys =
      p.replayFocusFrom game plan index current rev keys := by
  induction keys generalizing index current rev cache with
  | nil => rfl
  | cons k keys ih =>
    obtain ⟨s,i⟩ := current
    have ready : p.screenFor game plan s cache =
        p.prepareFocus game plan s := by rcases valid with rfl | rfl <;> rfl
    have spec := p.prepareFocus_advance game plan s i k
    rw [replayCached,replayFocusFrom]
    simp only [ready]
    cases h : (p.prepareFocus game plan s).advance i k with
    | error => rw [h] at spec; rw [spec]
    | ok pair =>
      obtain ⟨next,out⟩ := pair
      rw [h] at spec
      rw [spec.1]
      exact ih _ _ _ _ spec.2

/-- The indexed replay preserves the final change or the entire first-failure
report, including the accepted prefix's signals. -/
@[simp] theorem replayFocusIndexed_eq (start : S × I) (keys : List K) :
    p.replayFocusIndexed game plan start keys = p.replayFocus game plan start keys :=
  p.replayCached_eq game plan 0 start [] none keys (.inl rfl)

end Gamelib.Panel
