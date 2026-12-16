import Gamelib.Interaction.Focus
import Gamelib.Verification.Reachability

namespace Gamelib

variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]

namespace System
variable [DecidableEq S] [Hashable S] [Hashable I] (ui : System (FocusHistory S I × I) K E)

/-- Find the shortest input sequence that exceeds the allowed number of callers. -/
def focusOverflow (keys : List K) (limit depth : Nat) :=
  ui.findRoute keys limit fun x => depth < x.1.callers.length

theorem focusOverflow_spec (keys : List K) (limit depth : Nat) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧
      ∃ out, ui.replay path = some out ∧ depth < out.state.1.callers.length)
      limit (ui.focusOverflow keys limit depth) := by
  have h := ui.findRoute_sound (actions := keys) (limit := limit)
    (goal := fun x => depth < x.1.callers.length) rfl
  exact RouteResult.Spec.transfer h (fun path => by simp [Reaches])

end System

inductive NestingResult (K : Type) where
  | bounded (depth : Nat) (path : List K)
  | unbounded (setup loop : List K)
  | throughLimit (depth : Nat) (path : List K)
  | invalidCertificate
  deriving Repr, DecidableEq

namespace Panel
variable (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)
  (effect : S → A → S → FocusEffect)

-- A clear would erase the older callers, invalidating the repetition argument.
private def preserving : System S A E :=
  {game with step := fun s a => (game.step s a).filter fun out => effect s a out.state != .clear}

private def extend (x : FocusHistory S I × I) (older : List I) : FocusHistory S I × I :=
  (⟨x.1.screen,x.1.callers ++ older⟩,x.2)

private def segment (s : S) (i : I) : System (FocusHistory S I × I) K E :=
  ⟨(⟨s,[]⟩,i),fun x k => (p.modalStep (preserving game effect) plan effect x k).toOption⟩

private theorem extend_step (x : FocusHistory S I × I) (key : K) (older : List I)
    {out : Change (FocusHistory S I × I) E}
    (hit : (p.modalStep (preserving game effect) plan effect x key).toOption = some out) :
    (p.modalStep game plan effect (extend x older) key).toOption =
      some ⟨extend out.state older,out.signals⟩ := by
  obtain ⟨⟨s,stack⟩,i⟩ := x
  simp only [modalStep,focusStep,modal_scope,extend] at hit ⊢
  by_cases active : i ∈ p.focusScope plan s
  case neg => simp [active,Except.toOption] at hit
  cases move : (plan.moves s).step i key with
  | some j =>
    by_cases live : j ∈ p.focusScope plan s <;>
      simp [active,modalPlan,move,live,Except.toOption] at hit ⊢
    subst out
    simp
  | none =>
    cases act : plan.activate s i key with
    | none => simp [modalPlan,active,move,act,Except.toOption] at hit
    | some a =>
      cases step : game.step s a with
      | none =>
        simp [modalPlan,active,move,act,Except.toOption,System.withFocusHistory,preserving,step] at hit
      | some result =>
        cases op : effect s a result.state <;> cases stack <;>
          simp [modalPlan,active,move,act,Except.toOption,System.withFocusHistory,preserving,step,
            op,FocusEffect.update,Option.filter] at hit ⊢
        all_goals split at hit <;> simp_all
        all_goals
          rename_i he
          split at he <;> simp_all
          all_goals first | (rw [← he]; simp; done) | (split at he <;> simp_all <;> rw [← he] <;> simp)

variable (ui : System (FocusHistory S I × I) K E)

private theorem extend_run {start : I} (built : p.modalController game plan effect start = .ok ui)
    (s : S) (i : I) (x : FocusHistory S I × I) (keys : List K) (older : List I)
    {out : Change (FocusHistory S I × I) E}
    (hit : (p.segment game plan effect s i).runFrom x keys = some out) :
    ui.runFrom (extend x older) keys = some ⟨extend out.state older,out.signals⟩ := by
  have step (y : FocusHistory S I × I) (k : K) :
      ui.step y k = (p.modalStep game plan effect y k).toOption := by
    unfold modalController controller at built
    split at built <;> try contradiction
    split at built <;> try contradiction
    cases built
    rfl
  induction keys generalizing x out with
  | nil =>
    simp [System.runFrom] at hit
    subst out
    rfl
  | cons k ks ih =>
    rw [System.runFrom] at hit
    cases h : (p.segment game plan effect s i).step x k with
    | none => simp [h] at hit
    | some next =>
      cases t : (p.segment game plan effect s i).runFrom next.state ks with
      | none => simp [h,t] at hit
      | some rest =>
        simp [h,t] at hit
        subst out
        have lifted := p.extend_step game plan effect x k older (out := next) h
        rw [System.runFrom,step,lifted]
        simp [ih next.state t]

variable [DecidableEq S]

private def grows (s : S) (i : I) (x : FocusHistory S I × I) :=
  x.1.screen == s && x.2 == i && !x.1.callers.isEmpty

/-- Verify a reachable entry point and a repeatable caller-growing loop.
The loop must run from an empty stack without clearing it. -/
def checkFocusGrowth (keys setup loop : List K) : Bool :=
  (setup ++ loop).all keys.contains && (ui.replay setup).any fun entry =>
    let s := entry.state.1.screen
    let i := entry.state.2
    ((p.segment game plan effect s i).replay loop).any fun out => grows s i out.state

theorem checkFocusGrowth_unbounded {start : I}
    (built : p.modalController game plan effect start = .ok ui)
    {keys setup loop : List K} (ok : p.checkFocusGrowth game plan effect ui keys setup loop)
    (n : Nat) :
    ∃ out, ui.replay (setup ++ (List.replicate n loop).flatten) = some out ∧
      n ≤ out.state.1.callers.length ∧
      ∀ k ∈ setup ++ (List.replicate n loop).flatten, k ∈ keys := by
  simp only [checkFocusGrowth,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Option.any_eq_true,grows,beq_iff_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
  obtain ⟨allowed,entry,setupOk,result,loopOk,⟨screen,widget⟩,nonempty⟩ := ok
  have iter (n : Nat) : ∃ out, ui.replay (setup ++ (List.replicate n loop).flatten) = some out ∧
      n ≤ out.state.1.callers.length ∧ out.state.1.screen = entry.state.1.screen ∧
      out.state.2 = entry.state.2 := by
    induction n with
    | zero => exact ⟨entry,by simpa using setupOk,Nat.zero_le _,rfl,rfl⟩
    | succ n ih =>
      obtain ⟨last,run,depth,hs,hi⟩ := ih
      have more := p.extend_run game plan effect ui built entry.state.1.screen entry.state.2
        (⟨entry.state.1.screen,[]⟩,entry.state.2) loop last.state.1.callers (out := result) loopOk
      have same : extend (⟨entry.state.1.screen,[]⟩,entry.state.2) last.state.1.callers =
          last.state := by simp [extend,← hs,← hi]
      rw [same] at more
      refine ⟨⟨extend result.state last.state.1.callers,last.signals ++ result.signals⟩,
        ?_,?_,screen,widget⟩
      · rw [List.replicate_succ',List.flatten_append,List.flatten_singleton,← List.append_assoc,System.replay,
          System.run_append]
        unfold System.replay at run
        simp [run,more]
      · have pos := List.length_pos_iff.mpr nonempty
        simp only [extend,List.length_append]
        omega
  obtain ⟨out,run,le,_⟩ := iter n
  refine ⟨out,run,le,?_⟩
  intro k mem
  apply allowed
  rcases List.mem_append.mp mem with m | m
  · exact List.mem_append_left _ m
  · obtain ⟨xs,h,inside⟩ := List.mem_flatten.mp m
    have eq := (List.mem_replicate.mp h).2
    exact List.mem_append_right _ (eq ▸ inside)

variable [Hashable S] [Hashable I]

/-- Search for a setup and loop with separate inclusive key limits. Failure to
find a witness does not imply bounded nesting. -/
def findFocusGrowth (keys : List K) (setupLimit loopLimit : Nat) : Option (List K × List K) :=
  let loopAt := fun x : FocusHistory S I × I =>
    (p.segment game plan effect x.1.screen x.2).routeTo keys loopLimit (grows x.1.screen x.2)
  do
    let setup ← ui.routeTo keys setupLimit (fun x => (loopAt x).isSome)
    let entry ← ui.replay setup
    let loop ← loopAt entry.state
    if setup.length ≤ setupLimit ∧ loop.length ≤ loopLimit ∧
       p.checkFocusGrowth game plan effect ui keys setup loop then some (setup,loop) else none

theorem findFocusGrowth_sound {keys setup loop : List K} {setupLimit loopLimit : Nat}
    (h : p.findFocusGrowth game plan effect ui keys setupLimit loopLimit = some (setup,loop)) :
    setup.length ≤ setupLimit ∧ loop.length ≤ loopLimit ∧
    p.checkFocusGrowth game plan effect ui keys setup loop := by
  simp only [findFocusGrowth,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨a,_,_,_,b,_,hit⟩ := h
  split at hit
  · cases hit
    assumption
  · contradiction

/-- Check for a finite maximum before searching for repeatable growth. The
input limit also bounds the setup, while the loop has its own key limit. -/
def nesting (keys : List K) (limit loopLimit : Nat) : NestingResult K :=
  match ui.peak keys limit (fun x => x.1.callers.length) with
  | .exact depth path => .bounded depth path
  | .throughLimit depth path =>
    match p.findFocusGrowth game plan effect ui keys limit loopLimit with
    | some (setup,loop) => .unbounded setup loop
    | none => .throughLimit depth path
  | .invalidCertificate => .invalidCertificate

def NestingSpec (keys : List K) (limit loopLimit : Nat) : NestingResult K → Prop
  | .bounded depth path => ui.PeakSpec keys limit (fun x => x.1.callers.length) (.exact depth path)
  | .throughLimit depth path =>
    ui.PeakSpec keys limit (fun x => x.1.callers.length) (.throughLimit depth path)
  | .unbounded setup loop =>
    setup.length ≤ limit ∧ loop.length ≤ loopLimit ∧
    ∀ n, ∃ out, ui.replay (setup ++ (List.replicate n loop).flatten) = some out ∧
      n ≤ out.state.1.callers.length ∧
      ∀ k ∈ setup ++ (List.replicate n loop).flatten, k ∈ keys
  | .invalidCertificate => True

theorem nesting_sound {start : I} (built : p.modalController game plan effect start = .ok ui)
    (keys : List K) (limit loopLimit : Nat) :
    NestingSpec ui keys limit loopLimit (p.nesting game plan effect ui keys limit loopLimit) := by
  have peak := ui.peak_sound keys limit (fun x => x.1.callers.length)
  unfold nesting
  cases h : ui.peak keys limit (fun x => x.1.callers.length) <;> rw [h] at peak
  · exact peak
  · dsimp only
    split
    · rename_i setup loop found
      obtain ⟨a,b,checked⟩ := p.findFocusGrowth_sound game plan effect ui found
      exact ⟨a,b,p.checkFocusGrowth_unbounded game plan effect ui built checked⟩
    · exact peak
  · trivial

end Panel
end Gamelib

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

/-- Navigation to a widget and from that widget to any designated exit. -/
structure FocusPaths (I K : Type) where
  widget : I
  enter : RouteResult K
  leave : RouteResult K
  deriving Repr, DecidableEq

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

variable [Hashable I]

section
variable [DecidableEq S] [Hashable S] (ui : System (S × I) K E)
  (keys : List K) (pairs : List (K × K))

/-- Find a shortest controller prefix reaching a failed return check.
Only the prefix uses the search budget. The two probe keys are separate. -/
def findFocusReturnIssue (limit : Nat) : RouteResult K :=
  if pairs.isEmpty then .unreachable
  else ui.findRoute keys limit fun st => (p.focusReturnIssue plan st.1 st.2 pairs).isSome

theorem findFocusReturnIssue_spec (limit : Nat) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧ ∃ out,
      ui.replay path = some out ∧ ¬p.ReversibleFocus plan out.state.1 out.state.2 pairs)
      limit (p.findFocusReturnIssue plan ui keys pairs limit) := by
  unfold findFocusReturnIssue
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty,RouteResult.Spec,ReversibleFocus]
  apply RouteResult.Spec.transfer (ui.findRoute_sound (actions := keys) (limit := limit)
    (goal := fun st => (p.focusReturnIssue plan st.1 st.2 pairs).isSome) rfl)
  intro path
  simp [System.Reaches,← focusReturnIssue_eq_none,Option.isSome_iff_ne_none]

end

/-- Check every live in-scope widget with the supplied device keys. The scope
size bounds the number of moves in any shortest simple path. -/
def focusPaths (start : I) (keys : List K) (exits : List I) :
    Except (FocusIssue I) (List (FocusPaths I K)) :=
  let live := p.focusScope plan s
  if !p.valid then .error .invalidPanel
  else if !live.contains start then .error (.unavailable start)
  else .ok (live.map fun i =>
    ⟨i,(p.movement plan s start).findRoute keys live.length (· == i),
      (p.movement plan s i).findRoute keys live.length exits.contains⟩)

theorem focusPaths_spec {start : I} {keys : List K} {exits : List I}
    {rows : List (FocusPaths I K)}
    (checked : p.focusPaths plan s start keys exits = .ok rows) :
    rows.map FocusPaths.widget = p.focusScope plan s ∧
    ∀ row ∈ rows,
      (p.movement plan s start).RouteSpec keys (p.focusScope plan s).length
        (· == row.widget) row.enter ∧
      (p.movement plan s row.widget).RouteSpec keys (p.focusScope plan s).length
        exits.contains row.leave := by
  unfold focusPaths at checked
  dsimp only at checked
  split at checked
  · contradiction
  split at checked
  · contradiction
  cases checked
  constructor
  · simp [Function.comp_def]
  intro row mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨System.findRoute_sound _ rfl,System.findRoute_sound _ rfl⟩

end Panel
end Gamelib
