import Gamelib.Interaction.Interface
import Gamelib.Simulation.Dynamics
import Gamelib.Space.Navigation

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

/-- One event in a recording that can switch input devices. -/
inductive PanelInput (K P : Type) where
  | key (k : K)
  | click (input : Input Unit P Point2)
  deriving Repr, DecidableEq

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

private def missingMoves (keys : S → List K) (s : S) : List (I × K) :=
  ((p.focusScope plan s).flatMap fun i => (keys s).filterMap fun k =>
    if ((plan.moves s).step i k).isNone then some (i,k) else none).eraseDups

private theorem mem_missingMoves (keys : S → List K) (s : S) (i : I) (k : K) :
    (i,k) ∈ p.missingMoves plan keys s ↔
      i ∈ p.focusScope plan s ∧ k ∈ keys s ∧ (plan.moves s).step i k = none := by
  simp [missingMoves]
  grind

/-- Consume navigation keys at menu boundaries. Fill missing moves with
self-loops on live widgets. Existing moves keep priority, including blocked ones. -/
def reserveNavigation (keys : S → List K) : FocusPlan I S K A :=
  {plan with moves := fun s => plan.moves s ++
    (p.missingMoves plan keys s).map fun (i,k) => ⟨i,k,i⟩}

/-- Reserving keys neither introduces nor repairs duplicate transitions. -/
theorem reserveNavigation_deterministic (keys : S → List K) (s : S) :
    ((p.reserveNavigation plan keys).moves s).deterministic = (plan.moves s).deterministic := by
  have nd : (p.missingMoves plan keys s).Nodup := eraseDups_nodup _
  have disjoint (e : Edge I K) (mem : e ∈ plan.moves s) :
      (e.source,e.action) ∉ p.missingMoves plan keys s := by
    intro hit
    have missing := ((p.mem_missingMoves plan keys s _ _).mp hit).2.2
    simp [Transitions.step,List.find?_eq_none] at missing
    grind
  simp [reserveNavigation,Transitions.deterministic,Function.comp_def,List.nodup_append,nd]
  grind

theorem reserveNavigation_move (keys : S → List K) (s : S) (i : I) (k : K) :
    ((p.reserveNavigation plan keys).moves s).step i k =
      if i ∈ p.focusScope plan s ∧ k ∈ keys s ∧ (plan.moves s).step i k = none
      then some i else (plan.moves s).step i k := by
  simp only [← p.mem_missingMoves]
  let extra : Transitions I K := (p.missingMoves plan keys s).map fun (j,a) => ⟨j,a,j⟩
  let matchesKey := fun e : Edge I K => e.source == i && e.action == k
  change ((plan.moves s ++ extra).find? matchesKey).map Edge.target = _
  rw [List.find?_append]
  cases h : (plan.moves s).find? matchesKey with
  | some e =>
    have m : (plan.moves s).step i k = some e.target := by
      change ((plan.moves s).find? matchesKey).map Edge.target = _
      rw [h]; rfl
    simp [mem_missingMoves,m]
  | none =>
    have m : (plan.moves s).step i k = none := by
      change ((plan.moves s).find? matchesKey).map Edge.target = _
      rw [h]; rfl
    cases hit : extra.find? matchesKey with
    | none =>
      have miss : (i,k) ∉ p.missingMoves plan keys s := by
        intro mem
        have edge : (⟨i,k,i⟩ : Edge I K) ∈ extra := List.mem_map.mpr ⟨(i,k),mem,rfl⟩
        simpa [matchesKey] using List.find?_eq_none.mp hit _ edge
      simp [miss,m]
    | some e =>
      obtain ⟨⟨j,a⟩,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
      have eq := List.find?_some hit
      simp [matchesKey] at eq
      obtain ⟨rfl,rfl⟩ := eq
      simp [mem]

/-- At a live boundary, a reserved key succeeds without running an action.
Every other input retains its original outcome, including errors. -/
theorem reserveNavigation_step (keys : S → List K) (s : S) (i : I) (k : K) :
    p.focusStep game (p.reserveNavigation plan keys) (s,i) k =
      if i ∈ p.focusScope plan s ∧ k ∈ keys s ∧ (plan.moves s).step i k = none
      then .ok ⟨(s,i),[]⟩ else p.focusStep game plan (s,i) k := by
  have scope (t : S) : p.focusScope (p.reserveNavigation plan keys) t = p.focusScope plan t := rfl
  have act : (p.reserveNavigation plan keys).activate = plan.activate := rfl
  have restore : (p.reserveNavigation plan keys).restore = plan.restore := rfl
  by_cases live : i ∈ p.focusScope plan s <;> by_cases reserved : k ∈ keys s <;>
    cases h : (plan.moves s).step i k <;>
    simp [focusStep,scope,act,restore,reserveNavigation_move,live,reserved,h]

/-- Any successful sequence of keys reserved on the starting screen
preserves game state and emits no signals. Focus may move. -/
theorem reserveNavigation_run (keys : S → List K) {start : I} {ui : System (S × I) K E}
    (built : p.controller game (p.reserveNavigation plan keys) start = .ok ui)
    {s : S} {i : I} {inputs : List K} {out : Change (S × I) E}
    (reserved : ∀ k ∈ inputs, k ∈ keys s)
    (run : ui.runFrom (s,i) inputs = some out) :
    out.state.1 = s ∧ out.signals = [] := by
  have safe (j : I) (k : K) (key : k ∈ keys s) (c : Change (S × I) E)
      (hit : ui.step (s,j) k = some c) : c.state.1 = s ∧ c.signals = [] := by
    unfold controller at built
    split at built
    · contradiction
    split at built
    · cases built
      change (p.focusStep game (p.reserveNavigation plan keys) (s,j) k).toOption = some c at hit
      rw [reserveNavigation_step] at hit
      by_cases live : j ∈ p.focusScope plan s <;> cases h : (plan.moves s).step j k <;>
        simp [live,key,h,focusStep,Except.toOption] at hit <;> grind
    · contradiction
  induction inputs generalizing i out with
  | nil => simp [System.runFrom] at run; subst out; simp
  | cons k ks ih =>
    simp only [System.runFrom,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at run
    obtain ⟨⟨⟨t,j⟩,es⟩,hit,tail,rest,rfl⟩ := run
    obtain ⟨rfl,rfl⟩ := safe i k (reserved k (by simp)) _ hit
    simpa using ih (fun x hx => reserved x (by simp [hx])) rest

/-- Prefer the plan's restore target. When it disappears, keep the old
position among live widgets, clamped to the last remaining position.
An empty scope leaves the original lost-focus diagnostic intact. -/
def keepFocusIndex : FocusPlan I S K A :=
  {plan with restore := fun before i a after =>
    let target := plan.restore before i a after
    let live := p.focusScope plan after
    if live.contains target then target
    else if h : 0 < live.length then
      live[min ((p.focusScope plan before).idxOf i) (live.length-1)]'(
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega))
    else target}

omit [DecidableEq K] in
theorem keepFocusIndex_preferred (before : S) (i : I) (a : A) (after : S)
    (available : plan.restore before i a after ∈ p.focusScope plan after) :
    (p.keepFocusIndex plan).restore before i a after = plan.restore before i a after := by
  simp [keepFocusIndex,available]

omit [DecidableEq K] in
theorem keepFocusIndex_position (before : S) (i : I) (a : A) (after : S)
    (missing : plan.restore before i a after ∉ p.focusScope plan after)
    (nonempty : 0 < (p.focusScope plan after).length) :
    let live := p.focusScope plan after
    let pos := (p.focusScope plan before).idxOf i
    live[min pos (live.length-1)]? = some ((p.keepFocusIndex plan).restore before i a after) := by
  have lt : min ((p.focusScope plan before).idxOf i) ((p.focusScope plan after).length-1) <
      (p.focusScope plan after).length := by omega
  simp [keepFocusIndex,missing,nonempty,List.getElem?_eq_getElem lt]

omit [DecidableEq K] in
theorem keepFocusIndex_live (before : S) (i : I) (a : A) (after : S) :
    (p.keepFocusIndex plan).restore before i a after ∈ p.focusScope plan after ↔
      p.focusScope plan after ≠ [] := by
  constructor
  · intro mem empty
    rw [empty] at mem
    contradiction
  · intro nonempty
    by_cases available : plan.restore before i a after ∈ p.focusScope plan after
    · rwa [keepFocusIndex_preferred _ _ _ _ _ _ available]
    exact List.mem_of_getElem? (p.keepFocusIndex_position plan before i a after available
      (List.length_pos_iff.mpr nonempty))

/-- Once the game accepts an activation, only an empty destination scope can
prevent restoration under this policy. -/
theorem keepFocusIndex_activation {s : S} {i : I} {key : K} {a : A} {out : Change S E}
    (live : i ∈ p.focusScope plan s) (noMove : (plan.moves s).step i key = none)
    (activate : plan.activate s i key = some a) (accepted : game.step s a = some out) :
    p.focusStep game (p.keepFocusIndex plan) (s,i) key =
      if p.focusScope plan out.state = [] then .error (.lostFocus (plan.restore s i a out.state))
      else .ok ⟨(out.state,(p.keepFocusIndex plan).restore s i a out.state),out.signals⟩ := by
  have scope (ctx : S) : p.focusScope (p.keepFocusIndex plan) ctx = p.focusScope plan ctx := rfl
  have moves : (p.keepFocusIndex plan).moves = plan.moves := rfl
  have act : (p.keepFocusIndex plan).activate = plan.activate := rfl
  by_cases empty : p.focusScope plan out.state = []
  · have stale : (p.keepFocusIndex plan).restore s i a out.state = plan.restore s i a out.state := by
      simp [keepFocusIndex,empty]
    simp [focusStep,scope,moves,act,live,noMove,activate,accepted,empty,stale]
  · have target := (p.keepFocusIndex_live plan s i a out.state).mpr empty
    simp [focusStep,scope,moves,act,live,noMove,activate,accepted,empty,target]

theorem keepFocusIndex_step {current : S × I} {key : K} {out : Change (S × I) E}
    (hit : p.focusStep game plan current key = .ok out) :
    p.focusStep game (p.keepFocusIndex plan) current key = .ok out := by
  unfold focusStep at hit ⊢
  dsimp only at hit ⊢
  have scope (ctx : S) : p.focusScope (p.keepFocusIndex plan) ctx = p.focusScope plan ctx := rfl
  have moves : (p.keepFocusIndex plan).moves = plan.moves := rfl
  have act : (p.keepFocusIndex plan).activate = plan.activate := rfl
  simp only [scope,moves,act]
  split at hit
  · contradiction
  rename_i h
  simp only [h,Bool.false_eq_true,↓reduceIte]
  split at hit
  · exact hit
  split at hit
  · contradiction
  split at hit
  · contradiction
  split at hit
  · rename_i available
    simpa only [p.keepFocusIndex_preferred plan _ _ _ _ (List.contains_iff_mem.mp available),
      available,↓reduceIte] using hit
  · contradiction

/-- Switching to index fallback preserves every successful recording. -/
theorem keepFocusIndex_replay {start : I} {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui) :
    ∃ updated, p.controller game (p.keepFocusIndex plan) start = .ok updated ∧
      ∀ keys out, ui.replay keys = some out → updated.replay keys = some out := by
  unfold controller at built ⊢
  split at built
  · contradiction
  rename_i valid
  simp only [valid,Bool.false_eq_true,↓reduceIte]
  split at built
  · rename_i live
    have ok : (p.focusScope (p.keepFocusIndex plan) game.initial).contains start := live
    simp only [ok,↓reduceIte]
    cases built
    refine ⟨_,rfl,fun keys out run => System.runFrom_of_step _ _ ?_ run⟩
    intro s k c hit
    change (p.focusStep game plan s k).toOption = some c at hit
    cases h : p.focusStep game plan s k with
    | error => simp [h,Except.toOption] at hit
    | ok change =>
      simp [h,Except.toOption] at hit
      subst c
      exact congrArg Except.toOption (p.keepFocusIndex_step game plan h)
  · contradiction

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

/-- Keys follow the focus plan. A click activates the top widget only when enabled and
inside the current scope. Restore focus from the clicked widget. -/
def mixedStep (x : S × I) : PanelInput K P → Option (Change (S × I) E)
  | .key k => (p.focusStep game plan x k).toOption
  | .click i => do
    let w ← p.top x.1 i.value
    guard (w.enabled x.1 && plan.inScope x.1 w.id)
    let a ← w.handle i.control i.value
    let out ← game.step x.1 a
    let target := plan.restore x.1 w.id a out.state
    guard ((p.focusScope plan out.state).contains target)
    return ⟨(out.state,target),out.signals⟩

/-- A click can switch focus directly. The pointer binding, modal scope,
game step and destination focus must all permit the transition. -/
theorem mixedStep_click_iff (x : S × I) (i : Input Unit P Point2) (result : Change (S × I) E) :
    p.mixedStep game plan x (.click i) = some result ↔
      ∃ w a out, p.hit x.1 i.value = some w ∧ plan.inScope x.1 w ∧
        p.binding.resolve x.1 i = some a ∧ game.step x.1 a = some out ∧
        plan.restore x.1 w a out.state ∈ p.focusScope plan out.state ∧
        result = ⟨(out.state,plan.restore x.1 w a out.state),out.signals⟩ := by
  cases top : p.top x.1 i.value with
  | none => simp [mixedStep,hit,binding,top]
  | some w =>
    cases enabled : w.enabled x.1 <;> cases scope : plan.inScope x.1 w.id <;>
      simp [mixedStep,hit,binding,top,enabled,scope,guard,failure]
    cases action : w.handle i.control i.value with
    | none => simp
    | some a =>
      cases step : game.step x.1 a with
      | none => simp [step]
      | some out =>
        by_cases live : plan.restore x.1 w.id a out.state ∈ p.focusScope plan out.state <;>
          simp [step,live,eq_comm]

/-- Validate the panel and starting focus once. The controller accepts a
single recording of interleaved key presses and pointer clicks. -/
def mixedController (start : I) :
    Except (FocusIssue I) (System (S × I) (PanelInput K P) E) := do
  let ui ← p.controller game plan start
  return ⟨ui.initial,p.mixedStep game plan⟩

private def atBoundary (keys : S → List K) (x : S × I) : PanelInput K P → Bool
  | .click _ => false
  | .key k => (p.focusScope plan x.1).contains x.2 && (keys x.1).contains k &&
      ((plan.moves x.1).step x.2 k).isNone

/-- Remove only the self-loops introduced by reserving navigation keys.
Recompute reservations after each retained input. Preserve a rejected input
and its entire unprocessed suffix. Supply the original plan. -/
def stripBoundary (keys : S → List K) (x : S × I) : List (PanelInput K P) → List (PanelInput K P)
  | [] => []
  | a :: rest =>
    if p.atBoundary plan keys x a then stripBoundary keys x rest
    else match p.mixedStep game plan x a with
      | none => a :: rest
      | some c => a :: stripBoundary keys c.state rest

theorem stripBoundary_sublist (keys : S → List K) (x : S × I) (path : List (PanelInput K P)) :
    (p.stripBoundary game plan keys x path).Sublist path := by
  induction path generalizing x with
  | nil => exact .slnil
  | cons a rest ih =>
    rw [stripBoundary]
    split
    · exact .cons _ (ih _)
    split
    · exact List.Sublist.refl _
    · exact .cons_cons _ (ih _)

theorem stripBoundary_idempotent (keys : S → List K) (x : S × I) (path : List (PanelInput K P)) :
    p.stripBoundary game plan keys x (p.stripBoundary game plan keys x path) =
      p.stripBoundary game plan keys x path := by
  induction path generalizing x with
  | nil => rfl
  | cons a rest ih =>
    cases h : p.atBoundary plan keys x a <;> cases step : p.mixedStep game plan x a <;>
      simp [stripBoundary,h,step,ih]

private theorem boundary_step (keys : S → List K) (x : S × I) (a : PanelInput K P) :
    p.mixedStep game (p.reserveNavigation plan keys) x a =
      if p.atBoundary plan keys x a then some ⟨x,[]⟩ else p.mixedStep game plan x a := by
  cases x with
  | mk s i =>
    cases a with
    | click c => rfl
    | key k =>
      simp [mixedStep,reserveNavigation_step,atBoundary,and_assoc]
      split <;> simp_all [Except.toOption]

/-- Replay the shortened recording on the original controller. This preserves
rejection, final game state, focus and the full ordered signal list. -/
theorem stripBoundary_replay (keys : S → List K) {start : I}
    {base guarded : System (S × I) (PanelInput K P) E}
    (original : p.mixedController game plan start = .ok base)
    (reserved : p.mixedController game (p.reserveNavigation plan keys) start = .ok guarded)
    (x : S × I) (path : List (PanelInput K P)) :
    base.runFrom x (p.stripBoundary game plan keys x path) = guarded.runFrom x path := by
  have steps (q : FocusPlan I S K A) (ui : System (S × I) (PanelInput K P) E)
      (built : p.mixedController game q start = .ok ui) : ui.step = p.mixedStep game q := by
    unfold mixedController at built
    cases h : p.controller game q start <;> rw [h] at built <;> cases built
    rfl
  have first := steps _ _ original
  have second := steps _ _ reserved
  induction path generalizing x with
  | nil => rfl
  | cons a rest ih =>
    cases h : p.atBoundary plan keys x a with
    | true =>
      simp [stripBoundary,h,System.runFrom,second,boundary_step,ih]
      cases guarded.runFrom x rest <;> rfl
    | false =>
      cases step : p.mixedStep game plan x a <;>
        simp [stripBoundary,h,step,System.runFrom,first,second,boundary_step,ih]

private theorem keyStep_sound (s : S × I) (k : K) (out : Change (S × I) E)
    (step : (p.focusStep game plan s k).toOption = some out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ((out.state.1 = s.1 ∧ out.signals = []) ∨
      ∃ a, game.step s.1 a = some ⟨out.state.1,out.signals⟩) := by
  cases h : p.focusStep game plan s k <;> simp [h,Except.toOption] at step
  subst out
  exact p.focusStep_sound game plan h

theorem mixedStep_sound (s : S × I) (i : PanelInput K P) (out : Change (S × I) E)
    (step : p.mixedStep game plan s i = some out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ((out.state.1 = s.1 ∧ out.signals = []) ∨
      ∃ a, game.step s.1 a = some ⟨out.state.1,out.signals⟩) := by
  cases i with
  | key k => exact p.keyStep_sound game plan s k out step
  | click c =>
    obtain ⟨_,a,_,_,_,_,run,live,rfl⟩ := (p.mixedStep_click_iff game plan s c out).mp step
    exact ⟨live,.inr ⟨a,run⟩⟩

omit [DecidableEq I] [DecidableEq K] in
private theorem run_inputs {B : Type} (stepFn : S × I → B → Option (Change (S × I) E))
    (sound : ∀ s i out, stepFn s i = some out →
      out.state.2 ∈ p.focusScope plan out.state.1 ∧
      ((out.state.1 = s.1 ∧ out.signals = []) ∨
        ∃ a, game.step s.1 a = some ⟨out.state.1,out.signals⟩))
    (base s : S × I) (keys : List B) (out : Change (S × I) E)
    (live : s.2 ∈ p.focusScope plan s.1)
    (h : (System.mk base stepFn).runFrom s keys =
      some out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ∃ actions, actions.length ≤ keys.length ∧
      game.runFrom s.1 actions = some ⟨out.state.1,out.signals⟩ := by
  induction keys generalizing s out with
  | nil =>
    simp [System.runFrom] at h
    subst out
    exact ⟨live,[],Nat.le_refl _,rfl⟩
  | cons key keys ih =>
    rw [System.runFrom] at h
    cases ok : stepFn s key with
    | none => simp [ok] at h
    | some change =>
      cases tail : (System.mk base stepFn).runFrom
          change.state keys with
      | none => simp [ok,tail] at h
      | some rest =>
        simp [ok,tail] at h
        subst out
        obtain ⟨next,step⟩ := sound _ _ _ ok
        obtain ⟨final,actions,bound,run⟩ := ih change.state rest next tail
        refine ⟨final,?_⟩
        rcases step with ⟨same,quiet⟩ | ⟨a,accepted⟩
        · rw [same] at run
          exact ⟨actions,by simp; omega,by simpa [quiet] using run⟩
        · exact ⟨a::actions,by simpa using bound,by simp [System.runFrom,accepted,run]⟩

/-- Drop navigation keys from a successful replay. The remaining game actions
reach the same state with the same events, and focus ends on a live widget. -/
theorem controller_replay {start : I} {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui)
    {keys : List K} {out : Change (S × I) E} (h : ui.replay keys = some out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ∃ actions, actions.length ≤ keys.length ∧
      game.replay actions = some ⟨out.state.1,out.signals⟩ := by
  unfold controller at built
  split at built
  · contradiction
  split at built
  · rename_i live
    cases built
    exact p.run_inputs game plan _ (p.keyStep_sound game plan)
      (game.initial,start) (game.initial,start) keys out
      (List.contains_iff_mem.mp live) h
  · contradiction

/-- Every successful mixed recording ends in scope. A game replay with
at most one action per input reproduces the final state and ordered signals. -/
theorem mixedController_replay {start : I} {ui : System (S × I) (PanelInput K P) E}
    (built : p.mixedController game plan start = .ok ui)
    {inputs : List (PanelInput K P)} {out : Change (S × I) E} (h : ui.replay inputs = some out) :
    out.state.2 ∈ p.focusScope plan out.state.1 ∧
    ∃ actions, actions.length ≤ inputs.length ∧
      game.replay actions = some ⟨out.state.1,out.signals⟩ := by
  unfold mixedController controller at built
  split at built
  · contradiction
  split at built
  · rename_i live
    cases built
    exact p.run_inputs game plan _ (p.mixedStep_sound game plan)
      (game.initial,start) (game.initial,start) inputs out (List.contains_iff_mem.mp live) h
  · contradiction

/-- Tagging an existing key recording preserves the entire replay, including rejection. -/
theorem mixedController_keys {start : I} {keys : System (S × I) K E}
    {ui : System (S × I) (PanelInput K P) E}
    (keyboard : p.controller game plan start = .ok keys)
    (built : p.mixedController game plan start = .ok ui) (path : List K) :
    ui.replay (path.map PanelInput.key) = keys.replay path := by
  unfold mixedController at built
  rw [keyboard] at built
  cases built
  unfold controller at keyboard
  split at keyboard
  · contradiction
  split at keyboard
  · cases keyboard
    unfold System.replay
    generalize (game.initial,start) = x
    suffices ∀ s, (System.mk x (p.mixedStep game plan)).runFrom s (path.map PanelInput.key) =
        (System.mk x (fun y k => (p.focusStep game plan y k).toOption)).runFrom s path by
      exact this x
    induction path with
    | nil => intro s; rfl
    | cons k rest ih => intro s; simp only [List.map_cons,System.runFrom,mixedStep,ih]
  · contradiction

theorem controller_reachable {start : I} {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui)
    {x : S × I} (h : ui.Reachable x) :
    game.Reachable x.1 ∧ x.2 ∈ p.focusScope plan x.1 := by
  unfold controller at built
  split at built
  · contradiction
  split at built
  · rename_i live
    cases built
    induction h with
    | start => exact ⟨.start,List.contains_iff_mem.mp live⟩
    | @next s k c _ step ih =>
      change (p.focusStep game plan s k).toOption = some c at step
      cases e : p.focusStep game plan s k with
      | error => simp [e,Except.toOption] at step
      | ok out =>
        rw [e] at step
        change some out = some c at step
        cases step
        obtain ⟨active,same | action⟩ := p.focusStep_sound game plan e
        · exact ⟨same.1.symm ▸ ih.1,active⟩
        · obtain ⟨a,accepted⟩ := action
          exact ⟨.next ih.1 accepted,active⟩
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

end Panel
end Gamelib

namespace Gamelib

/-- How an accepted action affects the stack of widgets that opened dialogs. -/
inductive FocusEffect where
  | stay
  | push
  | pop
  | clear
  deriving DecidableEq, Repr

structure FocusHistory (S I : Type) where
  screen : S
  callers : List I := []
  deriving DecidableEq, Repr, Hashable

variable {I S P K A E : Type}

def FocusEffect.update (current : I) (callers : List I) : FocusEffect → Option (List I)
  | .stay => some callers
  | .push => some (current :: callers)
  | .pop => callers.tail?
  | .clear => some []

/-- Pair each action with the activating widget. Reject a pop on an empty stack. -/
def System.withFocusHistory (game : System S A E) (effect : S → A → S → FocusEffect) :
    System (FocusHistory S I) (I × A) E where
  initial := ⟨game.initial,[]⟩
  step h input := do
    let out ← game.step h.screen input.2
    let stack ← (effect h.screen input.2 out.state).update input.1 h.callers
    return ⟨⟨out.state,stack⟩,out.signals⟩

theorem System.withFocusHistory_run (game : System S A E) (effect : S → A → S → FocusEffect)
    {s : FocusHistory S I} {inputs : List (I × A)} {out : Change (FocusHistory S I) E}
    (ok : (game.withFocusHistory effect).runFrom s inputs = some out) :
    game.runFrom s.screen (inputs.map Prod.snd) = some ⟨out.state.screen,out.signals⟩ := by
  induction inputs generalizing s out with
  | nil =>
    simp [runFrom] at ok
    subst out
    rfl
  | cons input inputs ih =>
    rw [runFrom] at ok
    cases h : (game.withFocusHistory effect).step s input with
    | none => simp [h] at ok
    | some next =>
      cases tail : (game.withFocusHistory effect).runFrom next.state inputs with
      | none => simp [h,tail] at ok
      | some rest =>
        simp [h,tail] at ok
        subst out
        have step : game.step s.screen input.2 = some ⟨next.state.screen,next.signals⟩ := by
          simp only [withFocusHistory,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
          obtain ⟨change,accepted,stack,_,rfl⟩ := h
          exact accepted
        simp [runFrom,step,ih tail]

namespace Panel
variable (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)
  (effect : S → A → S → FocusEffect)

def withFocusHistory : Panel I (FocusHistory S I) P (I × A) where
  viewport := p.viewport
  widgets := p.widgets.map fun w =>
    { id := w.id, frame := w.frame
      visible := fun h => w.visible h.screen
      enabled := fun h => w.enabled h.screen
      handle := fun k pt => (w.handle k pt).map (w.id,·) }

variable [DecidableEq I]

/-- On pop, prefer the saved caller if it still belongs to the new focus scope.
Otherwise use the plan's ordinary restoration rule. -/
def modalPlan : FocusPlan I (FocusHistory S I) K (I × A) where
  moves h := plan.moves h.screen
  inScope h := plan.inScope h.screen
  activate h i k := (plan.activate h.screen i k).map (i,·)
  restore before i input after :=
    let fallback := plan.restore before.screen i input.2 after.screen
    match effect before.screen input.2 after.screen, before.callers with
    | .pop, caller :: _ =>
      if (p.focusScope plan after.screen).contains caller then caller else fallback
    | _, _ => fallback

theorem modal_scope (h : FocusHistory S I) :
    p.withFocusHistory.focusScope (p.modalPlan plan effect) h =
      p.focusScope plan h.screen := by
  simp [focusScope,focusOrder,shown,withFocusHistory,modalPlan,List.filter_map,Function.comp_def]

variable [DecidableEq K]

/-- Inspect a single key with the same diagnostics as focusStep. -/
def modalStep (current : FocusHistory S I × I) (key : K) :=
  p.withFocusHistory.focusStep (game.withFocusHistory effect) (p.modalPlan plan effect) current key

theorem modalStep_pop {s : S} {i caller : I} {older : List I} {key : K} {a : A}
    {out : Change S E} (live : i ∈ p.focusScope plan s)
    (noMove : (plan.moves s).step i key = none)
    (activate : plan.activate s i key = some a) (accepted : game.step s a = some out)
    (pop : effect s a out.state = .pop) (available : caller ∈ p.focusScope plan out.state) :
    p.modalStep game plan effect (⟨s,caller :: older⟩,i) key =
      .ok ⟨(⟨out.state,older⟩,caller),out.signals⟩ := by
  simp only [modalStep,focusStep,modal_scope]
  simp [modalPlan,live,noMove,activate,System.withFocusHistory,accepted,pop,FocusEffect.update,
    available]

theorem modalStep_push {s : S} {i : I} {older : List I} {key : K} {a : A}
    {out : Change S E} (live : i ∈ p.focusScope plan s)
    (noMove : (plan.moves s).step i key = none)
    (activate : plan.activate s i key = some a) (accepted : game.step s a = some out)
    (push : effect s a out.state = .push)
    (available : plan.restore s i a out.state ∈ p.focusScope plan out.state) :
    p.modalStep game plan effect (⟨s,older⟩,i) key =
      .ok ⟨(⟨out.state,i :: older⟩,plan.restore s i a out.state),out.signals⟩ := by
  simp only [modalStep,focusStep,modal_scope]
  simp [modalPlan,live,noMove,activate,System.withFocusHistory,accepted,push,FocusEffect.update,
    available]

def modalController (start : I) :=
  p.withFocusHistory.controller (game.withFocusHistory effect) (p.modalPlan plan effect) start

theorem modalController_replay {start : I} {ui : System (FocusHistory S I × I) K E}
    (built : p.modalController game plan effect start = .ok ui)
    {keys : List K} {out : Change (FocusHistory S I × I) E} (ok : ui.replay keys = some out) :
    out.state.2 ∈ p.focusScope plan out.state.1.screen ∧
    ∃ actions, actions.length ≤ keys.length ∧
      game.replay actions = some ⟨out.state.1.screen,out.signals⟩ := by
  obtain ⟨live,inputs,bound,run⟩ := p.withFocusHistory.controller_replay
    (game.withFocusHistory effect) (p.modalPlan plan effect) built ok
  rw [modal_scope] at live
  exact ⟨live,inputs.map Prod.snd,by simpa using bound,game.withFocusHistory_run effect run⟩

end Panel
end Gamelib
