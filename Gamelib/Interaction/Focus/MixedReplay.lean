import Gamelib.Interaction.Focus.Indexed
import Gamelib.Interaction.Focus.Mixed

/-! Diagnose the first rejected input when a recording switches between keys and clicks. -/

namespace Gamelib

/-- The zero-based input position, rejected event and reason. The change
contains the state, focus and signals from the entire accepted prefix. -/
structure MixedFailure (I S K P E : Type) where
  index : Nat
  input : PanelInput K P
  before : Change (S × I) E
  issue : MixedIssue I
  deriving Repr

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

private def replayFrom (index : Nat) (x : S × I) (rev : List E) :
    List (PanelInput K P) → Except (MixedFailure I S K P E) (Change (S × I) E)
  | [] => .ok ⟨x,rev.reverse⟩
  | input :: rest =>
    match p.mixedStepChecked game plan x input with
    | .error issue => .error ⟨index,input,⟨x,rev.reverse⟩,issue⟩
    | .ok out => replayFrom (index+1) out.state (out.signals.reverseAux rev) rest

/-- Replay from any state and widget. An empty recording returns the start.
A click may restore focus from an unavailable starting widget. To validate
the initial layout and focus first, use `mixedController`. -/
def replayMixed (start : S × I) (inputs : List (PanelInput K P)) :=
  p.replayFrom game plan 0 start [] inputs

section Indexed
variable [Hashable I] [Hashable K]

private def cachedStep (cache : Option (FocusIndex I S K A E)) (x : S × I) :
    PanelInput K P → Except (MixedIssue I) (Option (FocusIndex I S K A E) × Change (S × I) E)
  | .key k =>
    let screen := match cache with
      | none => p.prepareFocus game plan x.1
      | some index => index
    (screen.advance x.2 k).mapError MixedIssue.key
  | .click i => (p.mixedStepChecked game plan x (.click i)).map (none,·)

/-- A reusable position in a mixed recording. It retains the panel, game,
bindings, current state, accepted signals and any live key index. -/
structure MixedCursor (I S K P A E : Type) where
  private mk ::
  private resolve : Option (FocusIndex I S K A E) → S × I → PanelInput K P →
    Except (MixedIssue I) (Option (FocusIndex I S K A E) × Change (S × I) E)
  private index : Nat
  private state : S × I
  private rev : List E
  private cache : Option (FocusIndex I S K A E)

namespace MixedCursor
omit [DecidableEq I] [DecidableEq K] [Hashable I] [Hashable K]

variable (c : MixedCursor I S K P A E)

/-- The number of accepted events, also the zero-based index of the next event. -/
def position := c.index

/-- Read the game state and focus without traversing the accumulated signals. -/
def current := c.state

/-- Return the change since the start of the recording. Restoring signal order
takes time proportional to the number of emitted signals. -/
def finish : Change (S × I) E := ⟨c.state,c.rev.reverse⟩

/-- Stop before the first rejected input. The error pairs the cursor at
that exact position with the diagnostic. Feed a replacement and any remaining
events to that cursor to repair a recording without replaying its prefix. -/
def feedUntil (c : MixedCursor I S K P A E) : List (PanelInput K P) →
    Except (MixedCursor I S K P A E × MixedFailure I S K P E) (MixedCursor I S K P A E)
  | [] => .ok c
  | input :: rest =>
    match c.resolve c.cache c.state input with
    | .error issue => .error (c,⟨c.index,input,c.finish,issue⟩)
    | .ok (next,out) =>
      feedUntil ⟨c.resolve,c.index+1,out.state,out.signals.reverseAux c.rev,next⟩ rest

/-- Process one chunk. The first rejected event ends the chunk with an absolute
index and the accepted prefix across all chunks. The original cursor remains
available to try another branch. -/
def feed (inputs : List (PanelInput K P)) :
    Except (MixedFailure I S K P E) (MixedCursor I S K P A E) :=
  (c.feedUntil inputs).mapError Prod.snd

private theorem feed_cons (input : PanelInput K P) (rest : List (PanelInput K P)) :
    c.feed (input :: rest) =
      match c.resolve c.cache c.state input with
      | .error issue => .error ⟨c.index,input,c.finish,issue⟩
      | .ok (next,out) =>
        feed ⟨c.resolve,c.index+1,out.state,out.signals.reverseAux c.rev,next⟩ rest := by
  rw [feed,feedUntil]
  split <;> rfl

@[simp] theorem feed_nil : c.feed [] = .ok c := rfl

/-- Any split gives the same cursor on success and the same full report on failure. -/
theorem feed_append (first rest : List (PanelInput K P)) :
    c.feed (first ++ rest) = (c.feed first).bind (fun next => next.feed rest) := by
  induction first generalizing c with
  | nil => rfl
  | cons input first ih =>
    rw [List.cons_append,feed_cons,feed_cons]
    cases c.resolve c.cache c.state input with
    | error => rfl
    | ok pair => cases pair; exact ih _

/-- A successful chunk advances the input position once per event. -/
theorem feed_position {inputs : List (PanelInput K P)} {next : MixedCursor I S K P A E}
    (ok : c.feed inputs = .ok next) : next.position = c.position + inputs.length := by
  induction inputs generalizing c with
  | nil => simp at ok; simp [ok]
  | cons input rest ih =>
    rw [feed_cons] at ok
    split at ok
    · contradiction
    · have := ih _ ok
      simp only [position,List.length_cons] at this ⊢
      omega

/-- Feed any number of chunks without allocating a concatenated recording.
Empty chunks have no effect. A failure skips the remaining chunks. -/
theorem feed_flatten (chunks : List (List (PanelInput K P))) :
    c.feed chunks.flatten = chunks.foldlM (fun cursor inputs => cursor.feed inputs) c := by
  induction chunks generalizing c with
  | nil => rfl
  | cons first rest ih =>
    rw [List.flatten_cons,feed_append,List.foldlM_cons]
    cases c.feed first with
    | error => rfl
    | ok next => exact ih next

/-- The returned cursor represents the accepted part of this chunk.
The rejected input has not advanced the position or contributed signals. -/
theorem feedUntil_error {inputs : List (PanelInput K P)} {failure : MixedFailure I S K P E}
    {atFailure : MixedCursor I S K P A E}
    (bad : c.feedUntil inputs = .error (atFailure,failure)) :
    atFailure.position = failure.index ∧ atFailure.finish = failure.before ∧
    ∃ pre rest, inputs = pre ++ failure.input :: rest ∧
      failure.index = c.position + pre.length ∧ c.feed pre = .ok atFailure ∧
      atFailure.feed [failure.input] = .error failure := by
  induction inputs generalizing c with
  | nil => contradiction
  | cons input rest ih =>
    rw [feedUntil] at bad
    cases h : c.resolve c.cache c.state input with
    | error issue =>
      rw [h] at bad
      cases bad
      exact ⟨rfl,rfl,[],rest,rfl,rfl,rfl,by rw [feed_cons,h]⟩
    | ok pair =>
      obtain ⟨next,out⟩ := pair
      rw [h] at bad
      obtain ⟨pos,prior,pre,post,eq,idx,ok,stop⟩ := ih _ bad
      refine ⟨pos,prior,input :: pre,post,by simp [eq],?_,?_,stop⟩
      · simp only [position,List.length_cons] at idx ⊢
        omega
      · rw [feed_cons,h]
        exact ok

/-- Retrying from a failure cursor agrees with replaying the accepted
prefix of this chunk and then the replacement sequence from the original
cursor. The replacement may include an edited event and the untouched suffix. -/
theorem feedUntil_retry {inputs : List (PanelInput K P)} {failure : MixedFailure I S K P E}
    {atFailure : MixedCursor I S K P A E}
    (bad : c.feedUntil inputs = .error (atFailure,failure))
    (replacement : List (PanelInput K P)) :
    atFailure.feed replacement =
      c.feed (inputs.take (failure.index - c.position) ++ replacement) := by
  obtain ⟨_,_,pre,rest,eq,idx,ok,_⟩ := c.feedUntil_error bad
  rw [feed_append,eq,idx,Nat.add_sub_cancel_left,List.take_left,ok]
  rfl

end MixedCursor

/-- Start a recording at any state and widget. The first key prepares the
index. Starting a recording does not validate the layout or focus. -/
def beginMixed (start : S × I) : MixedCursor I S K P A E :=
  ⟨p.cachedStep game plan,0,start,[],none⟩

/-- Reuse key bindings across movement keys. Every successful click or key
activation invalidates the index, including actions that emit no signals.
Clicks always use the panel's current hit test. -/
def replayMixedIndexed (start : S × I) (inputs : List (PanelInput K P)) :=
  ((p.beginMixed game plan start).feed inputs).map MixedCursor.finish

private theorem cachedStep_spec (cache : Option (FocusIndex I S K A E)) (x : S × I)
    (input : PanelInput K P)
    (valid : cache = none ∨ cache = some (p.prepareFocus game plan x.1)) :
    match p.cachedStep game plan cache x input with
    | .error issue => p.mixedStepChecked game plan x input = .error issue
    | .ok (next,out) => p.mixedStepChecked game plan x input = .ok out ∧
        (next = none ∨ next = some (p.prepareFocus game plan out.state.1)) := by
  cases input with
  | click i =>
    rw [cachedStep]
    cases p.mixedStepChecked game plan x (.click i) with
    | error => rfl
    | ok => exact ⟨rfl,.inl rfl⟩
  | key k =>
    obtain ⟨s,i⟩ := x
    have spec := p.prepareFocus_advance game plan s i k
    rcases valid with rfl | rfl <;> simp only [cachedStep,mixedStepChecked] <;>
      cases h : (p.prepareFocus game plan s).advance i k with
      | error => rw [h] at spec; rw [spec]; rfl
      | ok pair =>
        obtain ⟨next,out⟩ := pair
        rw [h] at spec
        rw [spec.1]
        exact ⟨rfl,spec.2⟩

private theorem indexedFrom_eq (index : Nat) (x : S × I) (rev : List E)
    (cache : Option (FocusIndex I S K A E)) (inputs : List (PanelInput K P))
    (valid : cache = none ∨ cache = some (p.prepareFocus game plan x.1)) :
    ((MixedCursor.mk (p.cachedStep game plan) index x rev cache).feed inputs).map
      MixedCursor.finish =
      p.replayFrom game plan index x rev inputs := by
  induction inputs generalizing index x rev cache with
  | nil => rfl
  | cons input rest ih =>
    have spec := p.cachedStep_spec game plan cache x input valid
    rw [MixedCursor.feed_cons,replayFrom]
    dsimp only
    cases h : p.cachedStep game plan cache x input with
    | error => rw [h] at spec; rw [spec]; rfl
    | ok pair =>
      obtain ⟨next,out⟩ := pair
      rw [h] at spec
      rw [spec.1]
      exact ih _ _ _ _ spec.2

/-- Both implementations agree on the full result, including the first
rejected input, its cause and all earlier signals. -/
@[simp] theorem replayMixedIndexed_eq (start : S × I) (inputs : List (PanelInput K P)) :
    p.replayMixedIndexed game plan start inputs = p.replayMixed game plan start inputs :=
  p.indexedFrom_eq game plan 0 start [] none inputs (.inl rfl)

/-- Feeding and finishing a recording gives exactly the ordinary mixed replay,
including the accumulated signals and any failure details. -/
theorem beginMixed_feed (start : S × I) (inputs : List (PanelInput K P)) :
    ((p.beginMixed game plan start).feed inputs).map MixedCursor.finish =
      p.replayMixed game plan start inputs :=
  p.replayMixedIndexed_eq game plan start inputs

end Indexed

/-- Discarding the failure report agrees with replay on the validated mixed
controller. A successful result preserves the entire ordered signal list. -/
theorem replayMixed_controller {start : I} {ui : System (S × I) (PanelInput K P) E}
    (built : p.mixedController game plan start = .ok ui) (inputs : List (PanelInput K P)) :
    (p.replayMixed game plan (game.initial,start) inputs).toOption = ui.replay inputs := by
  unfold mixedController at built
  cases h : p.controller game plan start with
  | error => rw [h] at built; contradiction
  | ok c =>
    rw [h] at built
    cases built
    have same (index : Nat) (current : S × I) (rev : List E) :
        (p.replayFrom game plan index current rev inputs).toOption =
          (System.Internal.collect ⟨c.initial,p.mixedStep game plan⟩ current index rev inputs).toOption := by
      induction inputs generalizing current index rev with
      | nil => rfl
      | cons input rest ih =>
        rw [replayFrom,System.Internal.collect]
        simp only [← mixedStepChecked_eq]
        cases p.mixedStepChecked game plan current input with
        | error => rfl
        | ok => exact ih _ _ _
    rw [replayMixed,same,System.Internal.collect_eq,System.replay]
    simp [p.controller_initial game plan h]

/-- Replaying a keyboard recording as mixed input changes only the tags on
the rejected key and its cause. -/
theorem replayMixed_keys (start : S × I) (keys : List K) :
    p.replayMixed game plan start (keys.map PanelInput.key) =
      (p.replayFocus game plan start keys).mapError fun f =>
        ⟨f.index,.key f.key,f.before,.key f.issue⟩ := by
  have same (index : Nat) (x : S × I) (rev : List E) :
      p.replayFrom game plan index x rev (keys.map PanelInput.key) =
        (p.replayFocusFrom game plan index x rev keys).mapError fun f =>
          ⟨f.index,.key f.key,f.before,.key f.issue⟩ := by
    induction keys generalizing index x rev with
    | nil => rfl
    | cons k rest ih =>
      rw [List.map_cons,replayFrom,replayFocusFrom,mixedStepChecked]
      cases p.focusStep game plan x k with
      | error => rfl
      | ok => exact ih _ _ _
  exact same 0 start []

private theorem replayFrom_error (index : Nat) (x : S × I) (rev : List E)
    (inputs : List (PanelInput K P)) (failure : MixedFailure I S K P E) :
    p.replayFrom game plan index x rev inputs = .error failure ↔
      index ≤ failure.index ∧ inputs[failure.index - index]? = some failure.input ∧
      p.replayFrom game plan index x rev (inputs.take (failure.index - index)) = .ok failure.before ∧
      p.mixedStepChecked game plan failure.before.state failure.input = .error failure.issue := by
  induction inputs generalizing index x rev with
  | nil => simp [replayFrom]
  | cons input rest ih =>
    rw [replayFrom]
    cases h : p.mixedStepChecked game plan x input with
    | error issue =>
      constructor
      · intro eq
        cases eq
        simp [replayFrom,h]
      · rintro ⟨le,atKey,ok,bad⟩
        cases pos : failure.index - index with
        | zero =>
          rw [pos,List.take_zero,replayFrom] at ok
          rw [pos,List.getElem?_cons_zero] at atKey
          have := Except.ok.inj ok
          have idx : index = failure.index := by omega
          rw [← this,← Option.some.inj atKey] at bad
          simp only [h,Except.error.injEq] at bad
          rw [idx,Option.some.inj atKey,this,bad]
        | succ => rw [pos,List.take_succ_cons,replayFrom,h] at ok; contradiction
    | ok out =>
      simp only [ih]
      by_cases later : index < failure.index
      · rw [show failure.index - index = (failure.index - (index+1))+1 by omega,
          List.getElem?_cons_succ,List.take_succ_cons,replayFrom,h]
        simp [Nat.le_of_lt later,show index + 1 ≤ failure.index by omega]
      · simp only [show failure.index - index = 0 by omega,List.take_zero,replayFrom,
          List.getElem?_cons_zero]
        have lt : ¬ index + 1 ≤ failure.index := by omega
        simp only [lt,false_and,false_iff]
        rintro ⟨_,eq,ok,bad⟩
        rw [← Except.ok.inj ok,← Option.some.inj eq] at bad
        simp [h] at bad

/-- The index selects the rejected input. Replaying exactly the events before
that index yields the state and signals recorded in the diagnostic. -/
theorem replayMixed_error_iff (start : S × I) (inputs : List (PanelInput K P))
    (failure : MixedFailure I S K P E) :
    p.replayMixed game plan start inputs = .error failure ↔
      inputs[failure.index]? = some failure.input ∧
      p.replayMixed game plan start (inputs.take failure.index) = .ok failure.before ∧
      p.mixedStepChecked game plan failure.before.state failure.input = .error failure.issue := by
  simpa [replayMixed] using p.replayFrom_error game plan 0 start [] inputs failure

end Panel
end Gamelib
