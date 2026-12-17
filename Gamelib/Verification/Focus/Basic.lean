import Gamelib.Interaction.Focus.Basic

/-! Check movement and opposite keys on one screen without searching game states. -/

namespace Gamelib

/-- A reverse key may request an action even if the game later rejects it. -/
inductive FocusReturnFailure (I A : Type) where
  | unbound
  | activation (action : A)
  | blocked (widget : I)
  | redirected (widget : I)
  deriving DecidableEq, Repr

structure FocusReturnIssue (I K A : Type) where
  forward : K
  reverse : K
  destination : I
  failure : FocusReturnFailure I A
  deriving DecidableEq, Repr

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (plan : FocusPlan I S K A) (s : S)

private def movementFrom (live : List I) (moves : Transitions I K) (start : I) :
    System I K Unit :=
  ⟨start,fun i key =>
    if live.contains i then
      match moves.step i key with
      | some dest => if live.contains dest then some ⟨dest,[]⟩ else none
      | none => none
    else none⟩

/-- Only focus moves on the current screen. No key activates a widget. -/
def movement (start : I) : System I K Unit :=
  movementFrom (p.focusScope plan s) (plan.moves s) start

/-- Restricting a movement table preserves first-match priority even when
the first destination is outside the current focus scope. -/
theorem movement_step (start i : I) (key : K) :
    (p.movement plan s start).step i key =
      (((plan.moves s).restrictTo (p.focusScope plan s)).step i key).map
        (fun dest => ⟨dest,[]⟩) := by
  rw [Transitions.step_restrictTo]
  cases h : (plan.moves s).step i key with
  | none => simp [movement,movementFrom,h]
  | some dest =>
    by_cases live : i ∈ p.focusScope plan s <;>
      by_cases target : dest ∈ p.focusScope plan s <;>
        simp [movement,movementFrom,h,live,target,Option.filter]

/-- Every movement path replays on the controller without changing game state
or emitting events. -/
theorem movement_replay (game : System S A E) {initial : I} {ui : System (S × I) K E}
    (built : p.controller game plan initial = .ok ui)
    {start : I} {path : List K} {out : Change I Unit}
    (run : (p.movement plan s start).replay path = some out) :
    ui.runFrom (s,start) path = some ⟨(s,out.state),[]⟩ := by
  unfold controller at built
  split at built
  · contradiction
  split at built
  · cases built
    induction path generalizing start out with
    | nil =>
      simp [System.replay,System.runFrom] at run
      cases run
      rfl
    | cons key rest ih =>
      rw [System.replay,System.runFrom] at run
      rw [show (p.movement plan s start).initial = start from rfl] at run
      cases step : (p.movement plan s start).step start key with
      | none => simp [step] at run
      | some next =>
        rw [step] at run
        cases tail : (p.movement plan s start).runFrom next.state rest with
        | none => simp [tail] at run
        | some last =>
          simp [tail] at run
          subst out
          have replay := ih (start := next.state) (out := last) (by
            unfold System.replay
            rw [← System.runFrom_initial (p.movement plan s next.state) start]
            exact tail)
          have move : p.focusStep game plan (s,start) key = .ok ⟨(s,next.state),[]⟩ := by
            cases h : (plan.moves s).step start key with
            | none => simp [movement,movementFrom,h] at step
            | some dest =>
              simp [movement,movementFrom,h] at step
              grind [focusStep]
          rw [System.runFrom]
          simp only [move,Except.toOption,Option.bind_some,Option.bind_eq_bind] at replay ⊢
          simp [replay]
  · contradiction

private def returnCheck (nav : System I K Unit) (moves : Transitions I K)
    (activate : I → K → Option A) (start : I) (pair : K × K) :
    Option (FocusReturnIssue I K A) := do
  let next ← nav.step start pair.1
  guard (next.state != start)
  let report := fun reason => some (FocusReturnIssue.mk pair.1 pair.2 next.state reason)
  match nav.step next.state pair.2 with
  | some back => if back.state == start then none else report (.redirected back.state)
  | none =>
    match moves.step next.state pair.2 with
    | some id => report (.blocked id)
    | none =>
      match activate next.state pair.2 with
      | some action => report (.activation action)
      | none => report .unbound

/-- Check ordered key pairs in declaration order. Only forward moves that
change focus create a return obligation. -/
def focusReturnIssue (start : I) (pairs : List (K × K)) :=
  let moves := plan.moves s
  let nav := movementFrom (p.focusScope plan s) moves start
  pairs.findSome? (returnCheck nav moves (plan.activate s) start)

/-- Each actual move away from the starting widget must have a direct
reverse move. An activation that restores the same widget does not count. -/
def ReversibleFocus (start : I) (pairs : List (K × K)) : Prop :=
  let nav := p.movement plan s start
  ∀ pair ∈ pairs, ∀ next, nav.step start pair.1 = some next → next.state ≠ start →
    (nav.step next.state pair.2).map Change.state = some start

private theorem returnCheck_none (nav : System I K Unit) (moves : Transitions I K)
    (activate : I → K → Option A) (start : I) (pair : K × K) :
    returnCheck nav moves activate start pair = none ↔
      ∀ next, nav.step start pair.1 = some next → next.state ≠ start →
        (nav.step next.state pair.2).map Change.state = some start := by
  cases fwd : nav.step start pair.1 with
  | none => simp [returnCheck,fwd]
  | some next =>
    by_cases same : next.state = start
    · simp [returnCheck,fwd,same,guard,failure,pure]
    cases back : nav.step next.state pair.2 with
    | some dest => simp [returnCheck,fwd,same,back,guard,failure,pure]
    | none =>
      cases edge : moves.step next.state pair.2 <;> cases act : activate next.state pair.2 <;>
        simp [returnCheck,fwd,same,back,edge,act,guard,failure,pure]

theorem focusReturnIssue_eq_none (start : I) (pairs : List (K × K)) :
    p.focusReturnIssue plan s start pairs = none ↔ p.ReversibleFocus plan s start pairs := by
  simp only [focusReturnIssue,List.findSome?_eq_none_iff,returnCheck_none,ReversibleFocus,movement]

/-- The reported pair actually takes focus away and cannot move directly back. -/
theorem focusReturnIssue_some {start : I} {pairs : List (K × K)}
    {issue : FocusReturnIssue I K A}
    (hit : p.focusReturnIssue plan s start pairs = some issue) :
    let nav := p.movement plan s start
    (issue.forward,issue.reverse) ∈ pairs ∧ issue.destination ≠ start ∧
      (nav.step start issue.forward).map Change.state = some issue.destination ∧
      (nav.step issue.destination issue.reverse).map Change.state ≠ some start := by
  let nav := p.movement plan s start
  simp only [← show nav = p.movement plan s start from rfl]
  obtain ⟨⟨f,r⟩,mem,found⟩ := List.exists_of_findSome?_eq_some hit
  change returnCheck nav (plan.moves s) (plan.activate s) start (f,r) = some issue at found
  cases step : nav.step start f with
  | none => simp [returnCheck,step] at found
  | some next =>
    by_cases same : next.state = start
    · simp [returnCheck,step,same,guard,failure] at found
    cases back : nav.step next.state r with
    | some dest =>
      by_cases ok : dest.state = start
      · simp [returnCheck,step,same,guard,pure,back,ok] at found
      simp [returnCheck,step,same,guard,pure,back,ok] at found
      subst issue
      exact ⟨mem,same,by simp [step],by simp [back,ok]⟩
    | none =>
      cases edge : (plan.moves s).step next.state r <;> cases act : plan.activate s next.state r <;>
        simp [returnCheck,step,same,guard,pure,back,edge,act] at found <;>
        subst issue <;> simp [mem,same,step,back]

/-- A clean check guarantees a silent round trip on the actual controller. -/
theorem focusReturn_replay (game : System S A E) {initial : I} {ui : System (S × I) K E}
    (built : p.controller game plan initial = .ok ui)
    {start : I} {pairs : List (K × K)} {forward reverse : K} {next : Change I Unit}
    (clean : p.focusReturnIssue plan s start pairs = none) (mem : (forward,reverse) ∈ pairs)
    (hit : (p.movement plan s start).step start forward = some next)
    (moved : next.state ≠ start) :
    ui.runFrom (s,start) [forward,reverse] = some ⟨(s,start),[]⟩ := by
  have back := (p.focusReturnIssue_eq_none plan s start pairs).mp clean _ mem next hit moved
  obtain ⟨dest,step,eq⟩ := Option.map_eq_some_iff.mp back
  apply p.movement_replay plan s game built (out := ⟨start,next.signals ++ dest.signals⟩)
  change (p.movement plan s start).step next.state reverse = some dest at step
  unfold System.replay
  rw [show (p.movement plan s start).initial = start from rfl]
  simp [System.runFrom,hit,step,eq]

end Panel
end Gamelib
