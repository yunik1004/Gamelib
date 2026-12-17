import Gamelib.Verification.Reachability.Search
import Gamelib.Interaction.ScrollMotion

namespace Gamelib

/-- Apply a key, then let the view move for ticks. Set required to false
when the player can pass over this item without waiting for it to appear. -/
structure ScrollInput (K : Type) where
  key : K
  ticks : Nat
  required : Bool := true
  deriving Repr, DecidableEq, Hashable

inductive ScrollFault where
  | rejected
  | geometry (reason : ScrollIssue)
  | late (earliest : Option Nat)
  deriving Repr, DecidableEq, Hashable

/-- The offset is the actual position after this input's time allowance.
A fault describes this input only. -/
structure ScrollFrame (S I : Type) where
  focus : S × I
  offset : Point2
  fault : Option ScrollFault := none
  deriving Repr, DecidableEq, Hashable

namespace FocusScroll

variable {S I P A K E : Type} [DecidableEq I] (layout : FocusScroll S I)
  (panel : Panel I S P A) (speed : Nat)

/-- Advance from the sampled position. When no destination exists, keep the
current offset within the new screen limits. -/
def advance (state : S × I) (offset : Point2) (input : ScrollInput K) : ScrollFrame S I :=
  match layout.motion panel state offset with
  | .error issue =>
    ⟨state,(layout.scrollView panel state).clamp offset,
      if input.required then some (.geometry issue) else none⟩
  | .ok m =>
    ⟨state,m.atTick speed input.ticks,
      if input.required && input.ticks * speed < m.distance then some (.late (m.ticks speed))
      else none⟩

theorem advance_focus (state : S × I) (offset : Point2) (input : ScrollInput K) :
    (layout.advance panel speed state offset input).focus = state := by
  unfold advance
  split <;> rfl

theorem advance_ok (state : S × I) (offset : Point2) (input : ScrollInput K) :
    (layout.advance panel speed state offset input).fault = none ↔
      (input.required → layout.CanArrive panel state offset speed input.ticks) := by
  rw [← motion_iff]
  unfold advance
  cases layout.motion panel state offset <;> cases input.required <;> simp

/-- A finite late estimate is the exact total time needed from this input's
starting position. With zero speed a positive trip has no arrival tick. -/
theorem advance_late (state : S × I) (offset : Point2) (input : ScrollInput K)
    {earliest : Option Nat}
    (hit : (layout.advance panel speed state offset input).fault = some (.late earliest)) :
    input.required ∧ ¬layout.CanArrive panel state offset speed input.ticks ∧
      ∀ ticks, layout.CanArrive panel state offset speed ticks ↔
        ∃ t, earliest = some t ∧ t ≤ ticks := by
  have ok := layout.advance_ok panel speed state offset input
  rw [hit] at ok
  have bad : input.required ∧ ¬layout.CanArrive panel state offset speed input.ticks := by
    simp at ok
    exact ok
  refine ⟨bad.1,bad.2,fun ticks => ?_⟩
  rw [← arrival_iff]
  unfold advance at hit
  unfold arrival
  cases h : layout.motion panel state offset <;> rw [h] at hit
  · simp [bad.1] at hit
  · simp only [bad.1,Bool.true_and] at hit
    split at hit
    · cases hit
      rfl
    · contradiction

theorem advance_within (state : S × I) (offset : Point2) (input : ScrollInput K) :
    ScrollMotion.Within (layout.scrollView panel state).limit
      (layout.advance panel speed state offset input).offset := by
  unfold advance
  cases h : layout.motion panel state offset with
  | error => exact ⟨Nat.min_le_right _ _,Nat.min_le_right _ _⟩
  | ok m => exact (layout.motion_path panel state offset h speed input.ticks).1.2.1 _ (Nat.le_refl _)

/-- After a resize, measure the new sample against the clamped reference.
Their distance can grow by at most the movement budget. -/
theorem advance_bound (state : S × I) (offset reference : Point2) (input : ScrollInput K) :
    CameraRig.travel (layout.advance panel speed state offset input).offset
      ((layout.scrollView panel state).clamp reference) ≤
      input.ticks * speed + CameraRig.travel offset reference := by
  let v := layout.scrollView panel state
  apply Nat.le_trans (ScrollMotion.travel_triangle _ (v.clamp offset) _)
  refine Nat.add_le_add ?_ (clamp_travel v offset reference)
  unfold advance
  cases h : layout.motion panel state offset with
  | error => simp [v,CameraRig.travel]
  | ok m =>
    have start := (layout.motion_path panel state offset h speed input.ticks).1.1
    rw [m.atTick_zero] at start
    exact start ▸ m.travel_bound speed input.ticks

variable (ui : System (S × I) K E) (initial : Point2)

/-- Start before the first key. Keep controller signals and accept the same keys
even when the view misses a deadline. -/
def playback : System (ScrollFrame S I) (ScrollInput K) E where
  initial := ⟨ui.initial,(layout.scrollView panel ui.initial).clamp initial,none⟩
  step frame input := (ui.step frame.focus input.key).map fun out =>
    ⟨layout.advance panel speed out.state frame.offset input,out.signals⟩

private theorem run_projection (frame : ScrollFrame S I) (path : List (ScrollInput K)) :
    ((layout.playback panel speed ui initial).runFrom frame path).map
      (fun out => Change.mk out.state.focus out.signals) =
      ui.runFrom frame.focus (path.map ScrollInput.key) := by
  induction path generalizing frame with
  | nil => rfl
  | cons input path ih =>
    rw [System.runFrom,List.map_cons,System.runFrom]
    cases step : ui.step frame.focus input.key with
    | none => simp [playback,step]
    | some out =>
      let next := layout.advance panel speed out.state frame.offset input
      have tail := ih next
      have eq : next.focus = out.state := layout.advance_focus _ _ _ _ _
      rw [eq] at tail
      have hop : (layout.playback panel speed ui initial).step frame input = some ⟨next,out.signals⟩ := by
        simp [playback,step,next]
      simp only [hop,Option.bind_eq_bind,Option.bind_some,← tail]
      cases (layout.playback panel speed ui initial).runFrom next path <;> rfl

theorem playback_projection (path : List (ScrollInput K)) :
    ((layout.playback panel speed ui initial).replay path).map
      (fun out => Change.mk out.state.focus out.signals) =
      ui.replay (path.map ScrollInput.key) :=
  layout.run_projection panel speed ui initial _ path

private def scan (sys : System (ScrollFrame S I) (ScrollInput K) E)
    (frame : ScrollFrame S I) (index : Nat) : List (ScrollInput K) → Option (Nat × ScrollFault)
  | [] => none
  | input :: rest =>
    match sys.step frame input with
    | none => some (index,.rejected)
    | some out =>
      match out.state.fault with
      | some reason => some (index,reason)
      | none => scan sys out.state (index+1) rest

/-- Return the zero-based index and reason for the first rejected input or
missed requirement. Stop before processing later keys. -/
def firstFault (path : List (ScrollInput K)) :=
  let sys := layout.playback panel speed ui initial
  scan sys sys.initial 0 path

/-- Inspect the result at the end of a prefix, ignoring earlier display faults. -/
def endpointFault (result : Option (Change (ScrollFrame S I) E)) : Option ScrollFault :=
  match result with
  | none => some .rejected
  | some out => out.state.fault

omit [DecidableEq I] in
private theorem scan_spec (sys : System (ScrollFrame S I) (ScrollInput K) E)
    (frame : ScrollFrame S I) (index : Nat) (path : List (ScrollInput K)) :
    let issue := fun i => endpointFault (sys.runFrom frame (path.take (i+1)))
    match scan sys frame index path with
    | none => ∀ i, i < path.length → issue i = none
    | some (n,reason) => ∃ i, n = index+i ∧ i < path.length ∧ issue i = some reason ∧
        ∀ j, j < i → issue j = none := by
  induction path generalizing frame index with
  | nil => simp [scan]
  | cons a rest ih =>
    dsimp only
    rw [scan]
    cases step : sys.step frame a with
    | none => exact ⟨0,rfl,by simp,by simp [System.runFrom,step,endpointFault],by simp⟩
    | some out =>
      have head : endpointFault (sys.runFrom frame ((a :: rest).take 1)) = out.state.fault := by
        simp [System.runFrom,step,endpointFault]
      have tail (j : Nat) :
          endpointFault (sys.runFrom frame ((a :: rest).take (j+1+1))) =
          endpointFault (sys.runFrom out.state (rest.take (j+1))) := by
        cases e : sys.runFrom out.state (rest.take (j+1)) <;>
          simp [System.runFrom,step,e,endpointFault]
      dsimp only
      cases ok : out.state.fault with
      | some reason => exact ⟨0,rfl,by simp,head.trans ok,by simp⟩
      | none =>
        have spec := ih out.state (index+1)
        dsimp only at spec ⊢
        cases e : scan sys out.state (index+1) rest <;> rw [e] at spec
        · intro i bound
          cases i with
          | zero => exact head.trans ok
          | succ j => exact (tail j).trans (spec j (by simpa using bound))
        · rename_i pair
          obtain ⟨n,reason⟩ := pair
          obtain ⟨i,eq,lt,hit,prev⟩ := spec
          refine ⟨i+1,by omega,by simpa using lt,(tail i).trans hit,?_⟩
          rintro (_|j) before
          · exact head.trans ok
          · exact (tail j).trans (prev j (by omega))

theorem firstFault_spec (path : List (ScrollInput K)) :
    let sys := layout.playback panel speed ui initial
    let issue := fun i => endpointFault (sys.replay (path.take (i+1)))
    match layout.firstFault panel speed ui initial path with
    | none => ∀ i, i < path.length → issue i = none
    | some (i,reason) => i < path.length ∧ issue i = some reason ∧
        ∀ j, j < i → issue j = none := by
  let sys := layout.playback panel speed ui initial
  have spec := scan_spec sys sys.initial 0 path
  unfold firstFault
  dsimp only at spec ⊢
  cases e : scan sys sys.initial 0 path <;> rw [e] at spec
  · exact spec
  · rename_i pair
    obtain ⟨n,reason⟩ := pair
    obtain ⟨i,eq,rest⟩ := spec
    rw [Nat.zero_add] at eq
    subst n
    exact rest

/-- Check a suffix from a sampled position, skipping diagnostic allocation. -/
def passesFrom (focus : S × I) (offset : Point2) : List (ScrollInput K) → Bool
  | [] => true
  | input :: rest =>
    match ui.step focus input.key with
    | none => false
    | some out =>
      let frame := layout.advance panel speed out.state offset input
      if frame.fault.isSome then false else passesFrom out.state frame.offset rest

private theorem scan_none (frame : ScrollFrame S I) (index : Nat) (path : List (ScrollInput K)) :
    scan (layout.playback panel speed ui initial) frame index path = none ↔
      layout.passesFrom panel speed ui frame.focus frame.offset path := by
  induction path generalizing frame index with
  | nil => simp [scan,passesFrom]
  | cons input rest ih =>
    rw [scan,passesFrom]
    cases h : ui.step frame.focus input.key with
    | none => simp [playback,h]
    | some out =>
      have step : (layout.playback panel speed ui initial).step frame input =
          some ⟨layout.advance panel speed out.state frame.offset input,out.signals⟩ := by
        simp [playback,h]
      rw [step]
      dsimp only
      cases e : (layout.advance panel speed out.state frame.offset input).fault <;>
        simp [ih,advance_focus]

theorem firstFault_none (path : List (ScrollInput K)) :
    layout.firstFault panel speed ui initial path = none ↔
      layout.passesFrom panel speed ui ui.initial
        ((layout.scrollView panel ui.initial).clamp initial) path :=
  layout.scan_none panel speed ui initial _ _ _

variable [DecidableEq S] [Hashable S] [Hashable I] [DecidableEq K]

/-- Find a shortest accepted input sequence that misses a required display.
A rejected key has no transition and cannot cause a display failure. -/
def findMiss (choices : List (ScrollInput K)) (limit : Nat) :=
  (layout.playback panel speed ui initial).findRoute choices limit (·.fault.isSome)

theorem findMiss_sound (choices : List (ScrollInput K)) (limit : Nat) :
    RouteResult.Spec (fun path =>
      (∀ input ∈ path, input ∈ choices) ∧
      ∃ out, (layout.playback panel speed ui initial).replay path = some out ∧
        out.state.fault ≠ none) limit (layout.findMiss panel speed ui initial choices limit) := by
  let sys := layout.playback panel speed ui initial
  apply RouteResult.Spec.transfer (sys.findRoute_sound (actions := choices) (limit := limit)
    (goal := fun st => st.fault.isSome) rfl)
  intro path
  have eq (x : Option ScrollFault) : x.isSome ↔ x ≠ none := by cases x <;> simp
  simp [System.Reaches,sys,eq]

end FocusScroll
end Gamelib
