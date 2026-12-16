import Gamelib.Verification.Modal
import Gamelib.Verification.SignalRoute

namespace Gamelib.Panel

variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K] [DecidableEq A]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)
  (keys : List K) (s : S) (start : I) (a : A)

/-- A movement binding consumes the key even if its destination is disabled. -/
def activates (i : I) (k : K) : Bool :=
  ((plan.moves s).step i k).isNone && plan.activate s i k == some a &&
    (p.focusStep game plan (s,i) k).toOption.isSome

/-- Navigation on one screen followed by a single successful activation. -/
def Activates (path : List K) : Prop :=
  ∃ moves k out, path = moves ++ [k] ∧ (∀ key ∈ path, key ∈ keys) ∧
    (p.movement plan s start).replay moves = some out ∧ p.activates game plan s a out.state k

omit [DecidableEq A] in
private theorem controller_initial {initial : I} {ui : System (S × I) K E}
    (built : p.controller game plan initial = .ok ui) :
    ui.initial = (game.initial,initial) := by
  unfold controller at built
  split at built
  · cases built
  split at built
  · cases built
    rfl
  · cases built

omit [DecidableEq A] in
private theorem controller_step {initial : I} {ui : System (S × I) K E}
    (built : p.controller game plan initial = .ok ui) (x : S × I) (k : K) :
    ui.step x k = (p.focusStep game plan x k).toOption := by
  unfold controller at built
  split at built
  · cases built
  split at built
  · cases built
    rfl
  · cases built

theorem Activates.replay {p : Panel I S P A} {game : System S A E} {plan : FocusPlan I S K A}
    {keys path : List K} {s : S} {start initial : I} {a : A} {ui : System (S × I) K E}
    (hit : p.Activates game plan keys s start a path)
    (built : p.controller game plan initial = .ok ui) :
    ∃ out i, game.step s a = some out ∧
      ui.runFrom (s,start) path = some ⟨(out.state,i),out.signals⟩ := by
  obtain ⟨moves,k,c,rfl,_,run,act⟩ := hit
  have nav := p.movement_replay plan s game built run
  simp only [activates,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at act
  obtain ⟨⟨still,bound⟩,ok⟩ := act
  rw [System.run_append,nav]
  simp only [Option.bind_eq_bind,Option.bind_some,System.runFrom,p.controller_step game plan built]
  cases step : game.step s a with
  | none => simp [focusStep,still,bound,step,Except.toOption] at ok <;> grind
  | some out =>
    refine ⟨out,plan.restore s c.state a out.state,rfl,?_⟩
    simp [focusStep,still,bound,step,Except.toOption] at ok ⊢
    grind

variable [Hashable I]

/-- Return a shortest key sequence including the final activation key.
Build the controller first to validate the panel and opening focus. -/
def activationPath : RouteResult K :=
  let press := fun i => keys.find? (p.activates game plan s a i)
  let nav := p.movement plan s start
  match nav.findRoute keys (p.focusScope plan s).length (fun i => (press i).isSome) with
  | .found moves =>
    match nav.replay moves with
    | some out =>
      match press out.state with
      | some k => .found (moves ++ [k])
      | none => .invalidCertificate
    | none => .invalidCertificate
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

theorem activationPath_spec :
    RouteResult.Spec (p.Activates game plan keys s start a) ((p.focusScope plan s).length + 1)
      (p.activationPath game plan keys s start a) := by
  let goal := fun i => (keys.find? (p.activates game plan s a i)).isSome
  let nav := p.movement plan s start
  have reduce (xs) (ok : p.Activates game plan keys s start a xs) :
      ∃ moves, nav.Reaches keys goal moves ∧ xs.length = moves.length + 1 := by
    obtain ⟨moves,k,c,rfl,allowed,run,hit⟩ := ok
    simp only [List.forall_mem_append,List.mem_singleton,forall_eq] at allowed
    exact ⟨moves,⟨allowed.1,c,run,List.find?_isSome.mpr ⟨k,allowed.2,hit⟩⟩,by simp⟩
  have cert := nav.findRoute_sound (actions := keys) (limit := (p.focusScope plan s).length)
    (goal := goal) rfl
  unfold activationPath
  dsimp only
  cases h : nav.findRoute keys (p.focusScope plan s).length goal <;>
    rw [h] at cert
  case unreachable =>
    intro xs ok
    obtain ⟨moves,hit,_⟩ := reduce xs ok
    exact cert moves hit
  case cutoff =>
    intro xs ok
    obtain ⟨moves,hit,len⟩ := reduce xs ok
    rw [len]
    exact Nat.add_lt_add_right (cert moves hit) 1
  case invalidCertificate => trivial
  case found moves =>
    obtain ⟨⟨allowed,c,run,ready⟩,bound,best⟩ := cert
    obtain ⟨k,press⟩ := Option.isSome_iff_exists.mp ready
    simp only [nav] at run
    simp only [run,press]
    refine ⟨⟨moves,k,c,rfl,?_,run,List.find?_some press⟩,by simpa using bound,?_⟩
    · exact List.forall_mem_append.mpr ⟨allowed,by simpa using List.mem_of_find?_eq_some press⟩
    · intro xs ok
      obtain ⟨other,hit,len⟩ := reduce xs ok
      simpa [len] using best other hit

variable (required : S → List A)

/-- The first required action without a certified key sequence. A cutoff
or failed certificate leaves access undecided. -/
def activationGap? (x : S × I) : Option (A × RouteResult K) :=
  (required x.1).findSome? fun action =>
    match p.activationPath game plan keys x.1 x.2 action with
    | .found _ => none
    | result => some (action,result)

theorem activationGap_none (x : S × I) :
    p.activationGap? game plan keys required x = none ↔
      ∀ action ∈ required x.1, ∃ path, p.activationPath game plan keys x.1 x.2 action = .found path := by
  unfold activationGap?
  rw [List.findSome?_eq_none_iff]
  apply forall_congr'
  intro action
  apply forall_congr'
  intro _
  cases p.activationPath game plan keys x.1 x.2 action <;> simp

theorem activationGap_unreachable {x : S × I}
    (hit : p.activationGap? game plan keys required x = some (a,.unreachable)) :
    a ∈ required x.1 ∧ ∀ path, ¬ p.Activates game plan keys x.1 x.2 a path := by
  obtain ⟨before,b,after,rows,bad,_⟩ := List.findSome?_eq_some_iff.mp hit
  have cert := p.activationPath_spec game plan keys x.1 x.2 b
  cases h : p.activationPath game plan keys x.1 x.2 b <;> rw [h] at cert <;> simp [h] at bad
  subst b
  exact ⟨by simp [rows],cert⟩

variable [BEq S] [Hashable S]

/-- Search the controller, including intermediate focus positions.
The outer depth counts key presses before the access check. -/
def auditActions (ui : System (S × I) K E) (limit : Nat) : RouteResult K :=
  ui.findRoute keys limit fun x => (p.activationGap? game plan keys required x).isSome

variable [LawfulBEq S]

theorem auditActions_spec (ui : System (S × I) K E) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧
      ∃ out, ui.replay path = some out ∧ (p.activationGap? game plan keys required out.state).isSome)
      limit (p.auditActions game plan keys required ui limit) :=
  ui.findRoute_sound (actions := keys) (limit := limit)
    (goal := fun x => (p.activationGap? game plan keys required x).isSome) rfl

/-- From any reachable focus, the device can execute each required action
with exactly the game state change and signals prescribed by the game. -/
theorem auditActions_replay {initial : I} {ui : System (S × I) K E} {limit : Nat}
    (built : p.controller game plan initial = .ok ui)
    (clear : p.auditActions game plan keys required ui limit = .unreachable)
    {path : List K} {out : Change (S × I) E} (allowed : ∀ k ∈ path, k ∈ keys)
    (run : ui.replay path = some out) (want : a ∈ required out.state.1) :
    ∃ presses change i, p.Activates game plan keys out.state.1 out.state.2 a presses ∧
      game.step out.state.1 a = some change ∧
      ui.runFrom out.state presses = some ⟨(change.state,i),change.signals⟩ := by
  have cert := p.auditActions_spec game plan keys required ui limit
  rw [clear] at cert
  have noGap : p.activationGap? game plan keys required out.state = none := by
    cases h : p.activationGap? game plan keys required out.state with
    | none => rfl
    | some issue => exact (cert path ⟨allowed,out,run,by simp [h]⟩).elim
  obtain ⟨presses,found⟩ := (p.activationGap_none game plan keys required _).mp noGap a want
  have shortest := p.activationPath_spec game plan keys out.state.1 out.state.2 a
  rw [found] at shortest
  have hit := shortest.1
  obtain ⟨change,i,step,success⟩ := Activates.replay hit built
  exact ⟨presses,change,i,hit,step,success⟩

/-- When the requirement list covers every legal game action, a clear
device audit lifts every game trace to a key trace with the same events. -/
theorem auditActions_trace {initial : I} {ui : System (S × I) K E} {limit : Nat}
    (built : p.controller game plan initial = .ok ui)
    (clear : p.auditActions game plan keys required ui limit = .unreachable)
    (covers : ∀ state action c, game.step state action = some c → action ∈ required state)
    {actions : List A} {out : Change S E} (run : game.replay actions = some out) :
    ∃ path i, (∀ k ∈ path, k ∈ keys) ∧ ui.replay path = some ⟨(out.state,i),out.signals⟩ := by
  have lift {state : S} {before : List K} {i : I} {events : List E}
      (allowed : ∀ k ∈ before, k ∈ keys)
      (past : ui.replay before = some ⟨(state,i),events⟩)
      (xs : List A) (last : Change S E) (steps : game.runFrom state xs = some last) :
      ∃ path j, (∀ k ∈ path, k ∈ keys) ∧
        ui.replay path = some ⟨(last.state,j),events ++ last.signals⟩ := by
    induction xs generalizing state before i events last with
    | nil =>
      simp [System.runFrom] at steps
      subst last
      exact ⟨before,i,allowed,by simpa⟩
    | cons a rest ih =>
      cases step : game.step state a with
      | none => simp [System.runFrom,step] at steps
      | some next =>
        cases tail : game.runFrom next.state rest with
        | none => simp [System.runFrom,step,tail] at steps
        | some final =>
          simp [System.runFrom,step,tail] at steps
          subst last
          obtain ⟨presses,change,j,hit,agrees,play⟩ :=
            p.auditActions_replay game plan keys a required built clear allowed past
              (covers state a next step)
          change game.step state a = some change at agrees
          rw [step] at agrees
          cases agrees
          obtain ⟨_,_,_,_,useKeys,_⟩ := hit
          have more : ui.replay (before ++ presses) =
              some ⟨(next.state,j),events ++ next.signals⟩ := by
            unfold System.replay at past ⊢
            simp [System.run_append,past,play]
          simpa using ih (List.forall_mem_append.mpr ⟨allowed,useKeys⟩) more final tail
  have start := p.controller_initial game plan built
  have empty : ui.replay [] = some ⟨(game.initial,initial),[]⟩ := by
    simp [System.replay,System.runFrom,start]
  simpa using lift (by simp) empty actions out run

end Gamelib.Panel

namespace Gamelib.Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A) (start : I)

/-- Record the actual activations. A navigation key emits no action even
when it has a secondary binding. Use the same start as the controller. -/
def actionLog : System (S × I) K A where
  initial := (game.initial,start)
  step x k := (p.focusStep game plan x k).toOption.map fun c =>
    ⟨c.state,if ((plan.moves x.1).step x.2 k).isSome then []
      else (plan.activate x.1 x.2 k).toList⟩

/-- Recording preserves rejection as well as the final game and focus state. -/
theorem actionLog_endpoint {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui) (path : List K) :
    (p.actionLog game plan start).endpoint (game.initial,start) path =
      ui.endpoint ui.initial path := by
  rw [p.controller_initial game plan built]
  generalize (game.initial,start) = x
  induction path generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rw [System.endpoint,System.endpoint,p.controller_step game plan built]
    cases step : (p.focusStep game plan x k).toOption with
    | none => simp [actionLog,step]
    | some c => simpa [actionLog,step] using ih c.state

private theorem log_step {x : S × I} {key : K} {logged : Change (S × I) A}
    (ok : (p.actionLog game plan start).step x key = some logged) :
    ∃ events, p.focusStep game plan x key = .ok ⟨logged.state,events⟩ ∧
      game.runFrom x.1 logged.signals = some ⟨logged.state.1,events⟩ := by
  obtain ⟨s,i⟩ := x
  simp only [actionLog] at ok
  by_cases live : i ∈ p.focusScope plan s
  case neg => simp [focusStep,live,Except.toOption] at ok
  cases move : (plan.moves s).step i key with
  | some j =>
    by_cases active : j ∈ p.focusScope plan s <;>
      simp [focusStep,live,move,active,Except.toOption] at ok
    subst logged
    exact ⟨[],by simp [focusStep,live,move,active],rfl⟩
  | none =>
    cases act : plan.activate s i key with
    | none => simp [focusStep,live,move,act,Except.toOption] at ok
    | some a =>
      cases step : game.step s a with
      | none => simp [focusStep,live,move,act,step,Except.toOption] at ok
      | some c =>
        by_cases target : plan.restore s i a c.state ∈ p.focusScope plan c.state <;>
          simp [focusStep,live,move,act,step,target,Except.toOption] at ok
        subst logged
        exact ⟨c.signals,by simp [focusStep,live,move,act,step,target],
          by simp [System.runFrom,step]⟩

theorem actionLog_replay {ui : System (S × I) K E}
    (built : p.controller game plan start = .ok ui)
    {path : List K} {logged : Change (S × I) A}
    (run : (p.actionLog game plan start).replay path = some logged) :
    ∃ events, ui.replay path = some ⟨logged.state,events⟩ ∧
      game.replay logged.signals = some ⟨logged.state.1,events⟩ := by
  have aux (x : S × I) (ks : List K) (c : Change (S × I) A)
      (hit : (p.actionLog game plan start).runFrom x ks = some c) :
      ∃ events, ui.runFrom x ks = some ⟨c.state,events⟩ ∧
        game.runFrom x.1 c.signals = some ⟨c.state.1,events⟩ := by
    induction ks generalizing x c with
    | nil =>
      simp [System.runFrom] at hit
      subst c
      exact ⟨[],rfl,rfl⟩
    | cons k ks ih =>
      cases step : (p.actionLog game plan start).step x k with
      | none => simp [System.runFrom,step] at hit
      | some next =>
        cases tail : (p.actionLog game plan start).runFrom next.state ks with
        | none => simp [System.runFrom,step,tail] at hit
        | some last =>
          simp [System.runFrom,step,tail] at hit
          subst c
          obtain ⟨es,press,act⟩ := p.log_step game plan start step
          obtain ⟨rest,keys,acts⟩ := ih next.state last tail
          exact ⟨es ++ rest,by simp [System.runFrom,p.controller_step game plan built,press,
            Except.toOption,keys],by simp [System.run_append,act,acts]⟩
  have init := p.controller_initial game plan built
  unfold System.replay
  rw [init]
  exact aux _ path logged run

variable [BEq S] [Hashable S] [Hashable I] [DecidableEq A]

/-- Minimize the total device presses for a prescribed action sequence.
Search all focus positions after each activation. -/
def actionSequence (keys : List K) (actions : List A) (limit : Nat) :
    Except (FocusIssue I) (RouteResult K) := do
  let _ ← p.controller game plan start
  return (p.actionLog game plan start).signalRoute actions keys limit (fun _ => true)

variable [LawfulBEq S] {keys : List K} {actions : List A} {limit : Nat}

theorem actionSequence_spec {result : RouteResult K}
    (checked : p.actionSequence game plan start keys actions limit = .ok result) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧
      ∃ out, (p.actionLog game plan start).replay path = some out ∧ out.signals = actions)
      limit result := by
  unfold actionSequence at checked
  cases h : p.controller game plan start <;> rw [h] at checked
  · cases checked
  cases checked
  have spec := (p.actionLog game plan start).signalRoute_spec actions keys limit (fun _ => true)
  exact spec.transfer (by simp)

theorem actionSequence_replay {ui : System (S × I) K E} {path : List K}
    (built : p.controller game plan start = .ok ui)
    (found : p.actionSequence game plan start keys actions limit = .ok (.found path)) :
    ∃ out i, game.replay actions = some out ∧ ui.replay path = some ⟨(out.state,i),out.signals⟩ := by
  obtain ⟨⟨_,logged,run,same⟩,_,_⟩ := p.actionSequence_spec game plan start found
  obtain ⟨events,press,act⟩ := p.actionLog_replay game plan start built run
  rw [same] at act
  exact ⟨⟨logged.state.1,events⟩,logged.state.2,act,press⟩

end Gamelib.Panel

namespace Gamelib.Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K] [Hashable I]
  [BEq S] [Hashable S] (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)
  (start : I) (keys : List K) (required : S → I → List K) (limit : Nat)

/-- Find the shortest accepted key sequence reaching a broken focus requirement.
The depth counts only setup presses. The failing key comes from the local
requirements and need not be a setup key. Invalid panels and unavailable starting
widgets return controller errors before search. -/
def diagnoseRequiredKeys :
    Except (FocusIssue I) (RouteReport (S × I) K (K × FocusIssue I)) := do
  let ui ← p.controller game plan start
  return ui.findStateIssue (p.firstKeyIssue game plan required) keys limit

variable {start keys required limit} {ui : System (S × I) K E}
  {report : RouteReport (S × I) K (K × FocusIssue I)}

private theorem keyReport_eq
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseRequiredKeys game plan start keys required limit = .ok report) :
    ui.findStateIssue (p.firstKeyIssue game plan required) keys limit = report := by
  unfold diagnoseRequiredKeys at checked
  rw [built] at checked
  exact Except.ok.inj checked

/-- The reported setup replays to the stated screen and focus position. The
diagnostic is the first unmet requirement there, in the supplied order. -/
theorem diagnoseRequiredKeys_found {path : List K} {x : S × I} {k : K} {why : FocusIssue I}
    (built : p.controller game plan start = .ok ui)
    (found : p.diagnoseRequiredKeys game plan start keys required limit =
      .ok (.found path x (k,why))) :
    ui.endpoint ui.initial path = some x ∧
      p.focusStep game plan x k = .error why ∧
      ∃ prior rest, required x.1 x.2 = prior ++ k :: rest ∧
        ∀ b ∈ prior, ∃ out, p.focusStep game plan x b = .ok out := by
  obtain ⟨setup,hit⟩ := ui.findStateIssue_found _ _ _ (p.keyReport_eq game plan built found)
  exact ⟨setup,p.firstKeyIssue_spec game plan hit⟩

variable [LawfulBEq S]

/-- Shortest paths and exclusion bounds range over the setup keys. Each
destination uses its own list of required keys. -/
theorem diagnoseRequiredKeys_spec
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseRequiredKeys game plan start keys required limit = .ok report) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧
      ∃ out, ui.replay path = some out ∧
        (p.requiredKeys game plan required).test out.state = false) limit report.route := by
  rw [← p.keyReport_eq game plan built checked]
  apply RouteResult.Spec.transfer (ui.findStateIssue_sound _ _ _)
  intro path
  simp [System.Reaches,Option.isSome_iff_ne_none,firstKeyIssue_eq_none]

/-- Every required key succeeds after any accepted setup covered by the result.
A cutoff covers setup lengths up to and including the search limit. -/
theorem diagnoseRequiredKeys_clear
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseRequiredKeys game plan start keys required limit = .ok report)
    {path : List K} (bound : report.route.ExcludesThrough limit path.length)
    (allowed : ∀ k ∈ path, k ∈ keys)
    {out : Change (S × I) E} (run : ui.replay path = some out)
    {k : K} (needed : k ∈ required out.state.1 out.state.2) :
    ∃ next, p.focusStep game plan out.state k = .ok next := by
  have cert := p.diagnoseRequiredKeys_spec game plan built checked
  have ok : (p.requiredKeys game plan required).test out.state = true := by
    rw [← Bool.not_eq_false]
    intro bad
    exact cert.excludes bound (Nat.le_refl _) ⟨allowed,out,run,bad⟩
  exact (p.requiredKeys_iff game plan required out.state).mp ok k needed

end Gamelib.Panel

namespace Gamelib

/-- Observable effect of one controller key. Both successful outcomes include
the widget that receives focus. An error can itself be the expected response. -/
inductive KeyOutcome (I A : Type) where
  | move (target : I)
  | activate (action : A) (target : I)
  | error (why : FocusIssue I)
  deriving Repr, DecidableEq

structure KeyMismatch (I K A : Type) where
  key : K
  expected : KeyOutcome I A
  actual : KeyOutcome I A
  deriving Repr, DecidableEq

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)

section Observed
variable {R : Type} (observe : A → Change S E → R)

/-- Choose what to compare on activation. Include the action in the result
to distinguish bindings with identical game effects. The change contains
only this press's state and signals. -/
def keyOutcomeBy (x : S × I) (k : K) : KeyOutcome I R :=
  match p.focusStep game plan x k with
  | .error why => .error why
  | .ok out =>
    if ((plan.moves x.1).step x.2 k).isSome then .move out.state.2
    else match plan.activate x.1 x.2 k with
      | some a => .activate (observe a ⟨out.state.1,out.signals⟩) out.state.2
      | none => .error .unbound

end Observed

/-- Classify a key at the current focus. A matching move consumes the key
before activation, even when the move fails. -/
def keyOutcome (x : S × I) (k : K) : KeyOutcome I A :=
  p.keyOutcomeBy game plan (fun a _ => a) x k

/-- Movement preserves game state and emits no signals. An activation identifies
the exact action and preserves its state change and ordered signals. -/
theorem keyOutcome_sound (x : S × I) (k : K) :
    match p.keyOutcome game plan x k with
    | .error why => p.focusStep game plan x k = .error why
    | .move i => (plan.moves x.1).step x.2 k = some i ∧
        p.focusStep game plan x k = .ok ⟨(x.1,i),[]⟩
    | .activate a i => (plan.moves x.1).step x.2 k = none ∧ plan.activate x.1 x.2 k = some a ∧
        ∃ out, game.step x.1 a = some out ∧ plan.restore x.1 x.2 a out.state = i ∧
          p.focusStep game plan x k = .ok ⟨(out.state,i),out.signals⟩ := by
  by_cases live : x.2 ∈ p.focusScope plan x.1
  · cases move : (plan.moves x.1).step x.2 k with
    | some i =>
      by_cases active : i ∈ p.focusScope plan x.1 <;>
        simp [keyOutcome,keyOutcomeBy,focusStep,live,move,active]
    | none =>
      cases act : plan.activate x.1 x.2 k with
      | none => simp [keyOutcome,keyOutcomeBy,focusStep,live,move,act]
      | some a =>
        cases step : game.step x.1 a with
        | none => simp [keyOutcome,keyOutcomeBy,focusStep,live,move,act,step]
        | some c =>
          by_cases target : plan.restore x.1 x.2 a c.state ∈ p.focusScope plan c.state <;>
            simp [keyOutcome,keyOutcomeBy,focusStep,live,move,act,step,target]
  · simp [keyOutcome,keyOutcomeBy,focusStep,live]

section Observed
variable {R : Type} (observe : A → Change S E → R)

/-- A projected activation comes from the actual binding, game transition
and restored focus. Errors and moves retain their original meaning. -/
theorem keyOutcomeBy_sound (x : S × I) (k : K) :
    match p.keyOutcomeBy game plan observe x k with
    | .error why => p.focusStep game plan x k = .error why
    | .move i => (plan.moves x.1).step x.2 k = some i ∧
        p.focusStep game plan x k = .ok ⟨(x.1,i),[]⟩
    | .activate value i => (plan.moves x.1).step x.2 k = none ∧
        ∃ a out, plan.activate x.1 x.2 k = some a ∧ game.step x.1 a = some out ∧
          observe a out = value ∧ plan.restore x.1 x.2 a out.state = i ∧
          p.focusStep game plan x k = .ok ⟨(out.state,i),out.signals⟩ := by
  have h := p.keyOutcome_sound game plan x k
  cases result : p.keyOutcome game plan x k with
  | error why =>
    rw [result] at h
    simp [keyOutcomeBy, h]
  | move i =>
    rw [result] at h
    obtain ⟨move,step⟩ := h
    simp [keyOutcomeBy,step,move]
  | activate a i =>
    rw [result] at h
    obtain ⟨move,act,out,step,target,run⟩ := h
    simp only [keyOutcomeBy,run,move,Option.isSome_none,act,Bool.false_eq_true,↓reduceIte]
    exact ⟨trivial,a,out,rfl,step,rfl,target,rfl⟩

variable [DecidableEq R] (expected : S → I → List (K × KeyOutcome I R))

/-- Compare each expectation at the same position. Report the first projected mismatch
in list order, including conflicting expectations for the same key. -/
def firstKeyMismatchBy (x : S × I) : Option (KeyMismatch I K R) :=
  (expected x.1 x.2).findSome? fun (k,want) =>
    let actual := p.keyOutcomeBy game plan observe x k
    if actual = want then none else some ⟨k,want,actual⟩

theorem firstKeyMismatchBy_eq_none (x : S × I) :
    p.firstKeyMismatchBy game plan observe expected x = none ↔
      ∀ k want, (k,want) ∈ expected x.1 x.2 → p.keyOutcomeBy game plan observe x k = want := by
  simp [firstKeyMismatchBy,List.findSome?_eq_none_iff,Prod.forall]

theorem firstKeyMismatchBy_spec {x : S × I} {mismatch : KeyMismatch I K R}
    (hit : p.firstKeyMismatchBy game plan observe expected x = some mismatch) :
    mismatch.actual = p.keyOutcomeBy game plan observe x mismatch.key ∧
    mismatch.actual ≠ mismatch.expected ∧
    ∃ prior rest, expected x.1 x.2 = prior ++ (mismatch.key,mismatch.expected) :: rest ∧
      ∀ k want, (k,want) ∈ prior → p.keyOutcomeBy game plan observe x k = want := by
  obtain ⟨prior,⟨k,want⟩,rest,eq,fail,passed⟩ := List.findSome?_eq_some_iff.mp hit
  simp at fail
  obtain ⟨ne,rfl⟩ := fail
  exact ⟨rfl,ne,prior,rest,eq,by simpa [Prod.forall] using passed⟩

variable [Hashable I] [BEq S] [Hashable S] (start : I) (keys : List K) (limit : Nat)

/-- Find a shortest accepted setup for a key that produces the wrong response.
Check the opening position at depth zero. The mismatching key is not part of
the setup. An invalid panel or unavailable start returns a controller error. -/
def diagnoseKeyMismatchBy :
    Except (FocusIssue I) (RouteReport (S × I) K (KeyMismatch I K R)) := do
  let ui ← p.controller game plan start
  return ui.findStateIssue (p.firstKeyMismatchBy game plan observe expected) keys limit

variable {start keys limit} {ui : System (S × I) K E}
  {report : RouteReport (S × I) K (KeyMismatch I K R)}

private theorem mismatchReportBy_eq
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseKeyMismatchBy game plan observe expected start keys limit = .ok report) :
    ui.findStateIssue (p.firstKeyMismatchBy game plan observe expected) keys limit = report := by
  unfold diagnoseKeyMismatchBy at checked
  rw [built] at checked
  exact Except.ok.inj checked

/-- The setup reaches the reported position and the first discrepancy there
is exactly the one returned by the search. -/
theorem diagnoseKeyMismatchBy_found {path : List K} {x : S × I} {issue : KeyMismatch I K R}
    (built : p.controller game plan start = .ok ui)
    (found : p.diagnoseKeyMismatchBy game plan observe expected start keys limit =
      .ok (.found path x issue)) :
    ui.endpoint ui.initial path = some x ∧ p.firstKeyMismatchBy game plan observe expected x = some issue :=
  ui.findStateIssue_found _ _ _ (p.mismatchReportBy_eq game plan observe expected built found)

variable [LawfulBEq S]

/-- Shortest paths and exclusions concern the supplied setup keys. The keys
tested at the destination come from the local expectations. -/
theorem diagnoseKeyMismatchBy_spec
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseKeyMismatchBy game plan observe expected start keys limit = .ok report) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧
      ∃ out, ui.replay path = some out ∧
        ∃ k want, (k,want) ∈ expected out.state.1 out.state.2 ∧
          p.keyOutcomeBy game plan observe out.state k ≠ want) limit report.route := by
  rw [← p.mismatchReportBy_eq game plan observe expected built checked]
  apply RouteResult.Spec.transfer (ui.findStateIssue_sound _ _ _)
  intro path
  simp [System.Reaches,Option.isSome_iff_ne_none,firstKeyMismatchBy_eq_none]

/-- Every local expectation holds after an accepted setup within the certified
bound, including expectations that a key must be rejected. -/
theorem diagnoseKeyMismatchBy_clear
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseKeyMismatchBy game plan observe expected start keys limit = .ok report)
    {path : List K} (bound : report.route.ExcludesThrough limit path.length)
    (allowed : ∀ k ∈ path, k ∈ keys)
    {out : Change (S × I) E} (run : ui.replay path = some out)
    {k : K} {want : KeyOutcome I R} (listed : (k,want) ∈ expected out.state.1 out.state.2) :
    p.keyOutcomeBy game plan observe out.state k = want := by
  apply Classical.byContradiction
  intro bad
  exact (p.diagnoseKeyMismatchBy_spec game plan observe expected built checked).excludes bound
    (Nat.le_refl _) ⟨allowed,out,run,k,want,listed,bad⟩

end Observed

variable [DecidableEq A] (expected : S → I → List (K × KeyOutcome I A))

/-- Compare each expectation at the same position. Report the first mismatch
in list order, including conflicting expectations for the same key. -/
def firstKeyMismatch (x : S × I) : Option (KeyMismatch I K A) :=
  p.firstKeyMismatchBy game plan (fun a _ => a) expected x

theorem firstKeyMismatch_eq_none (x : S × I) :
    p.firstKeyMismatch game plan expected x = none ↔
      ∀ k want, (k,want) ∈ expected x.1 x.2 → p.keyOutcome game plan x k = want :=
  p.firstKeyMismatchBy_eq_none game plan (fun a _ => a) expected x

theorem firstKeyMismatch_spec {x : S × I} {mismatch : KeyMismatch I K A}
    (hit : p.firstKeyMismatch game plan expected x = some mismatch) :
    mismatch.actual = p.keyOutcome game plan x mismatch.key ∧
    mismatch.actual ≠ mismatch.expected ∧
    ∃ prior rest, expected x.1 x.2 = prior ++ (mismatch.key,mismatch.expected) :: rest ∧
      ∀ k want, (k,want) ∈ prior → p.keyOutcome game plan x k = want :=
  p.firstKeyMismatchBy_spec game plan (fun a _ => a) expected hit

variable [Hashable I] [BEq S] [Hashable S] (start : I) (keys : List K) (limit : Nat)

/-- Find a shortest accepted setup for a key that produces the wrong response.
Check the opening position at depth zero. The mismatching key is not part of
the setup. An invalid panel or unavailable start returns a controller error. -/
def diagnoseKeyMismatch :
    Except (FocusIssue I) (RouteReport (S × I) K (KeyMismatch I K A)) :=
  p.diagnoseKeyMismatchBy game plan (fun a _ => a) expected start keys limit

variable {start keys limit} {ui : System (S × I) K E}
  {report : RouteReport (S × I) K (KeyMismatch I K A)}

/-- The setup reaches the reported position and the first discrepancy there
is exactly the one returned by the search. -/
theorem diagnoseKeyMismatch_found {path : List K} {x : S × I} {issue : KeyMismatch I K A}
    (built : p.controller game plan start = .ok ui)
    (found : p.diagnoseKeyMismatch game plan expected start keys limit =
      .ok (.found path x issue)) :
    ui.endpoint ui.initial path = some x ∧ p.firstKeyMismatch game plan expected x = some issue :=
  p.diagnoseKeyMismatchBy_found game plan (fun a _ => a) expected built found

variable [LawfulBEq S]

/-- Shortest paths and exclusions concern the supplied setup keys. The keys
tested at the destination come from the local expectations. -/
theorem diagnoseKeyMismatch_spec
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseKeyMismatch game plan expected start keys limit = .ok report) :
    RouteResult.Spec (fun path => (∀ k ∈ path, k ∈ keys) ∧
      ∃ out, ui.replay path = some out ∧
        ∃ k want, (k,want) ∈ expected out.state.1 out.state.2 ∧
          p.keyOutcome game plan out.state k ≠ want) limit report.route :=
  p.diagnoseKeyMismatchBy_spec game plan (fun a _ => a) expected built checked

/-- Every local expectation holds after an accepted setup within the certified
bound, including expectations that a key must be rejected. -/
theorem diagnoseKeyMismatch_clear
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseKeyMismatch game plan expected start keys limit = .ok report)
    {path : List K} (bound : report.route.ExcludesThrough limit path.length)
    (allowed : ∀ k ∈ path, k ∈ keys)
    {out : Change (S × I) E} (run : ui.replay path = some out)
    {k : K} {want : KeyOutcome I A} (listed : (k,want) ∈ expected out.state.1 out.state.2) :
    p.keyOutcome game plan out.state k = want :=
  p.diagnoseKeyMismatchBy_clear game plan (fun a _ => a) expected built checked bound allowed run listed

end Panel
end Gamelib
