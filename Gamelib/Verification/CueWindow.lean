import Gamelib.Verification.CostRoute
import Gamelib.Verification.ReplayAudit
import Gamelib.Verification.Cues
import Gamelib.Verification.Observation
import Gamelib.Verification.Reachability

namespace Gamelib

/-- All triggers and outputs of a single tick. A newly triggered response
can occur on this same tick at delay zero. -/
structure CueTick (E K C I : Type) where
  triggers : List (E × K) := []
  outputs : List (Cue E C I) := []
  deriving Repr, DecidableEq

/-- Delays are relative to one trigger. The game clock is absent from the key. -/
structure CueWindow (E K C I : Type) where
  id : E
  kind : K
  age : Nat
  outputs : List (Nat × C × I) := []
  deriving Repr, DecidableEq, Hashable

inductive CueTickIssue (E I : Type) where
  | duplicate (id : E)
  | orphan (index : Nat) (id : E)
  | response (id : E) (issues : List (CueIssue I))
  deriving Repr, DecidableEq

namespace CueWindow
variable {E K C I : Type} (w : CueWindow E K C I)

def trace : Timeline Nat (Cue E C I) :=
  w.outputs.map fun (delay,channel,asset) => ⟨delay,w.id,channel,asset⟩

def plan (program : CueProgram K C I) := program.plan [⟨0,w.id,w.kind⟩]

def pending (program : CueProgram K C I) : Bool :=
  (w.plan program).rules.any fun rule => w.age < rule.trigger.atTime + rule.delay.last

def record [DecidableEq E] (events : List (Cue E C I)) : CueWindow E K C I :=
  {w with outputs := w.outputs ++ events.filterMap fun e =>
    if e.cause == w.id then some (w.age,e.channel,e.asset) else none}

theorem pending_iff (program : CueProgram K C I) :
    w.pending program ↔ ∃ r ∈ program.responses w.kind, w.age < r.delay.last := by
  simp [pending,plan,CueProgram.plan,List.any_eq_true]

end CueWindow

namespace CueTick
variable {E K C I : Type} [DecidableEq E] (tick : CueTick E K C I)
  (previous : List (CueWindow E K C I))

def windows : List (CueWindow E K C I) :=
  let older := previous.map fun w => {w with age := w.age+1}
  let new := tick.triggers.map fun (id,kind) => (⟨id,kind,0,[]⟩ : CueWindow E K C I)
  (older ++ new).map fun w => w.record tick.outputs

variable (program : CueProgram K C I)

/-- Drop a window only after checking its last inclusive tick. -/
def retain := (tick.windows previous).filter (·.pending program)

theorem retain_iff (w : CueWindow E K C I) :
    w ∈ tick.retain previous program ↔ w ∈ tick.windows previous ∧
      ∃ r ∈ program.responses w.kind, w.age < r.delay.last := by
  simp only [retain,List.mem_filter,CueWindow.pending_iff]

variable [DecidableEq C] [DecidableEq I]

private def checkWindow (closed : Bool) (w : CueWindow E K C I) : Option (CueTickIssue E I) :=
  let issues := (w.plan program).recordingIssues ⟨w.age,w.trace,closed⟩
  if issues.isEmpty then none else some (.response w.id issues)

private def duplicate : List E → Option E
  | [] => none
  | i :: rest => if i ∈ rest then some i else duplicate rest

private theorem duplicate_none (ids : List E) : duplicate ids = none ↔ ids.Nodup := by
  induction ids with
  | nil => simp [duplicate]
  | cons i ids ih => by_cases h : i ∈ ids <;> simp [duplicate,h,ih]

private def validate (active : List (CueWindow E K C I)) (closed : Bool) :
    Option (CueTickIssue E I) :=
  let ids := active.map CueWindow.id
  match duplicate ids with
  | some id => some (.duplicate id)
  | none =>
    match tick.outputs.zipIdx.find? (fun (c,_) => !ids.contains c.cause) with
    | some (c,i) => some (.orphan i c.cause)
    | none => active.findSome? (checkWindow program closed)

/-- Check the current tick before discarding expired windows. Set closed
on the last tick to report unfinished response windows. -/
def check (closed : Bool := false) :=
  tick.validate program (tick.windows previous) closed

theorem check_iff (closed : Bool) :
    tick.check previous program closed = none ↔
      let active := tick.windows previous
      let ids := active.map CueWindow.id
      ids.Nodup ∧ (∀ c ∈ tick.outputs, c.cause ∈ ids) ∧
        ∀ w ∈ active, (w.plan program).recordingIssues ⟨w.age,w.trace,closed⟩ = [] := by
  let active := tick.windows previous
  let ids := active.map CueWindow.id
  have coverage :
      tick.outputs.zipIdx.find? (fun (c,_) => !ids.contains c.cause) = none ↔
        ∀ c ∈ tick.outputs, c.cause ∈ ids := by
    rw [List.find?_eq_none]
    simp [List.mem_iff_getElem?]
    grind
  have clean (w : CueWindow E K C I) : checkWindow program closed w = none ↔
      (w.plan program).recordingIssues ⟨w.age,w.trace,closed⟩ = [] := by simp [checkWindow]
  unfold check validate
  dsimp only
  rw [← duplicate_none,← coverage]
  cases duplicate ids <;> cases tick.outputs.zipIdx.find? (fun (c,_) => !ids.contains c.cause) <;>
    simp [List.findSome?_eq_none_iff,clean]

/-- Every discarded window on a successful tick satisfies the closed plan. -/
theorem retired_accepts {closed : Bool} (ok : tick.check previous program closed = none)
    {w : CueWindow E K C I} (active : w ∈ tick.windows previous)
    (retired : w ∉ tick.retain previous program) :
    (w.plan program).accepts w.age w.trace := by
  have clean := ((tick.check_iff previous program closed).mp ok).2.2 w active
  have deadlines : ∀ r ∈ (w.plan program).rules, r.trigger.atTime + r.delay.last ≤ w.age := by
    have done : ¬w.pending program := fun h => retired (List.mem_filter.mpr ⟨active,h⟩)
    simpa [CueWindow.pending,List.any_eq_true] using done
  simpa [CuePlan.recordingIssues,CuePlan.liveIssues_closed _ deadlines,CuePlan.issues_iff] using clean

end CueTick

namespace CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I) (game : System S A F) (read : S → A → Change S F → CueTick E K C I)
  (closed : S → Bool)

/-- Add relative response windows to a game with one tick per accepted input.
Each transition emits at most one problem. No full trace is stored. -/
def watch : System (S × List (CueWindow E K C I)) A (CueTickIssue E I) where
  initial := (game.initial,[])
  step current a := do
    let out ← game.step current.1 a
    let tick := read current.1 a out
    let active := tick.windows current.2
    let problem := tick.validate program active (closed out.state)
    return ⟨(out.state,active.filter (·.pending program)),problem.toList⟩

theorem watch_endpoint (s : S) (windows : List (CueWindow E K C I)) (path : List A) :
    ((program.watch game read closed).endpoint (s,windows) path).map Prod.fst =
      game.endpoint s path := by
  induction path generalizing s windows with
  | nil => rfl
  | cons a rest ih =>
    rw [System.endpoint,System.endpoint]
    cases h : game.step s a with
    | none => simp [watch,h]
    | some out => simp [watch,h] at ih ⊢; exact ih _ _

private def issue (_ : S × List (CueWindow E K C I)) (_ : A)
    (out : Option (Change (S × List (CueWindow E K C I)) (CueTickIssue E I))) :=
  out.bind fun result => result.signals.head?

def diagnoseTicks (path : List A) : Option (CueTickIssue E I) :=
  (program.watch game read closed).firstInputIssue issue (game.initial,[]) path

variable [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq K]
  [Hashable E] [Hashable K] [Hashable C] [Hashable I]

def findTickIssue (actions : List A) (limit : Nat) : RouteResult A :=
  (program.watch game read closed).findInputIssue issue actions limit

theorem findTickIssue_spec (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      (program.diagnoseTicks game read closed path).isSome)
      limit (program.findTickIssue game read closed actions limit) :=
  (program.watch game read closed).findInputIssue_sound issue actions limit

theorem findTickIssue_unreachable {actions : List A} {limit : Nat}
    (clear : program.findTickIssue game read closed actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions)
    {s : S} {windows : List (CueWindow E K C I)}
    (seen : (program.watch game read closed).Reachable (s,windows))
    {a : A} {out : Change S F} (step : game.step s a = some out) :
    (read s a out).check windows program (closed out.state) = none := by
  let m := program.watch game read closed
  have projected {x} (h : m.Reachable x) : game.Reachable x.1 := by
    induction h with
    | start => exact .start
    | @next x b c prev hit ih =>
      cases orig : game.step x.1 b with
      | none => simp [m,watch,orig] at hit
      | some next =>
        simp [m,watch,orig] at hit
        subst c
        exact .next ih orig
  have all : ∀ x, m.Reachable x → ∀ b c, m.step x b = some c → b ∈ actions := by
    intro x h b c hit
    cases orig : game.step x.1 b with
    | none => simp [m,watch,orig] at hit
    | some next => exact covers _ (projected h) _ _ orig
  let tick := read s a out
  have h : m.step (s,windows) a =
      some ⟨(out.state,tick.retain windows program),(tick.check windows program (closed out.state)).toList⟩ := by
    simp [m,watch,step,tick,CueTick.retain,CueTick.check]
  have ok := m.findInputIssue_unreachable issue clear all seen h
  simpa [issue,tick] using ok

end CueProgram
end Gamelib

namespace Gamelib.CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I) (game : System S A F) (read : S → A → Change S F → CueTick E K C I)
  (closed : S → Bool)

/-- If at most rate triggers arrive per tick and each delay ends by horizon,
the monitor retains at most rate times horizon windows at every depth. -/
theorem watch_bound (rate horizon : Nat)
    (arrivals : ∀ s a out, game.step s a = some out → (read s a out).triggers.length ≤ rate)
    (deadlines : ∀ k, ∀ r ∈ program.responses k, r.delay.last ≤ horizon)
    {x} (seen : (program.watch game read closed).Reachable x) :
    x.2.length ≤ rate * horizon := by
  have aux {y} (h : (program.watch game read closed).Reachable y) :
      (∀ w ∈ y.2, w.age < horizon) ∧
      ∀ n : Nat, (y.2.filter fun w => w.age < n).length ≤ rate * n := by
    induction h with
    | start => simp [watch]
    | @next prev a out _ hit ih =>
      cases step : game.step prev.1 a with
      | none => simp [watch,step] at hit
      | some c =>
        simp [watch,step] at hit
        subst out
        let tick := read prev.1 a c
        change (∀ w ∈ tick.retain prev.2 program, w.age < horizon) ∧
          ∀ n : Nat, ((tick.retain prev.2 program).filter fun w => w.age < n).length ≤ rate * n
        constructor
        · intro w mem
          obtain ⟨_,r,hr,active⟩ := (tick.retain_iff prev.2 program w).mp mem
          exact Nat.lt_of_lt_of_le active (deadlines _ _ hr)
        · intro n
          apply Nat.le_trans (List.Sublist.length_le
            (List.Sublist.filter (fun w => decide (w.age < n))
              (show (tick.retain prev.2 program).Sublist (tick.windows prev.2) from
                List.filter_sublist)))
          cases n with
          | zero => simp
          | succ n =>
            have size : tick.triggers.length ≤ rate := arrivals _ _ _ step
            have prior := ih.2 n
            simp [CueTick.windows,List.filter_map,List.filter_append,Function.comp_def,
              CueWindow.record,Nat.mul_succ]
            have := List.length_filter_le (fun _ => true) tick.triggers
            omega
  obtain ⟨ages,bound⟩ := aux seen
  have all : (x.2.filter fun w => w.age < horizon) = x.2 :=
    List.filter_eq_self.mpr fun w hw => decide_eq_true (ages w hw)
  simpa only [all] using bound horizon

end Gamelib.CueProgram

namespace Gamelib

inductive CueBatchIssue (E I : Type) where
  | tick (index : Nat) (problem : CueTickIssue E I)
  | unfinished (id : E)
  deriving Repr, DecidableEq

namespace CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I)

/-- Process a batch in order. Indices count ticks within the input.
Closing checks for remaining requests without advancing the clock. -/
def runTicks (previous : List (CueWindow E K C I)) (ticks : List (CueTick E K C I))
    (closed : Bool := false) (offset : Nat := 0) :
    Except (CueBatchIssue E I) (List (CueWindow E K C I)) :=
  match ticks with
  | [] =>
    match closed,previous with
    | true,w :: _ => .error (.unfinished w.id)
    | _,_ => .ok previous
  | tick :: rest =>
    let active := tick.windows previous
    match tick.validate program active false with
    | some problem => .error (.tick offset problem)
    | none => runTicks (active.filter (·.pending program)) rest closed (offset+1)

theorem runTicks_cons (previous : List (CueWindow E K C I)) (tick : CueTick E K C I)
    (rest : List (CueTick E K C I)) (closed : Bool) (offset : Nat) :
    program.runTicks previous (tick :: rest) closed offset =
      match tick.check previous program with
      | some problem => .error (.tick offset problem)
      | none => program.runTicks (tick.retain previous program) rest closed (offset+1) := by
  rw [runTicks]
  rfl

/-- Splitting a batch preserves the first error and its original tick number. -/
theorem runTicks_append (previous : List (CueWindow E K C I)) (xs ys : List (CueTick E K C I))
    (closed : Bool) (offset : Nat) :
    program.runTicks previous (xs ++ ys) closed offset =
      match program.runTicks previous xs false offset with
      | .error issue => .error issue
      | .ok next => program.runTicks next ys closed (offset + xs.length) := by
  induction xs generalizing previous offset with
  | nil => simp [runTicks]
  | cons tick rest ih =>
    rw [List.cons_append,runTicks_cons,runTicks_cons]
    cases tick.check previous program <;> simp [ih,Nat.add_assoc,Nat.add_comm 1]

theorem runTicks_closed {previous next : List (CueWindow E K C I)}
    {ticks : List (CueTick E K C I)} {offset : Nat}
    (ok : program.runTicks previous ticks true offset = .ok next) : next = [] := by
  induction ticks generalizing previous offset with
  | nil => cases previous <;> simp [runTicks] at ok; exact ok
  | cons tick rest ih =>
    rw [runTicks_cons] at ok
    split at ok
    · contradiction
    exact ih ok

theorem runTicks_failure {previous : List (CueWindow E K C I)}
    {ticks : List (CueTick E K C I)} {closed : Bool} {offset index : Nat}
    {problem : CueTickIssue E I}
    (hit : program.runTicks previous ticks closed offset = .error (.tick index problem)) :
    ∃ prior tick rest windows, ticks = prior ++ tick :: rest ∧ index = offset + prior.length ∧
      program.runTicks previous prior false offset = .ok windows ∧
      tick.check windows program = some problem := by
  induction ticks generalizing previous offset with
  | nil => cases previous <;> cases closed <;> simp [runTicks] at hit
  | cons tick rest ih =>
    rw [runTicks_cons] at hit
    cases h : tick.check previous program with
    | some issue =>
      simp [h] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨[],tick,rest,previous,rfl,rfl,by simp [runTicks],h⟩
    | none =>
      rw [h] at hit
      obtain ⟨prior,bad,suffix,windows,rfl,rfl,ok,why⟩ := ih hit
      refine ⟨tick :: prior,bad,suffix,windows,rfl,by simp; omega,?_,why⟩
      rw [runTicks_cons,h]
      exact ok

variable (game : System S A F) (read : S → A → Change S F → List (CueTick E K C I))
  (closed : S → Bool)

/-- Each accepted input supplies zero or more ticks. This monitor emits
only the first failure and then stops accepting inputs. -/
def watchBatches : System (S × Option (List (CueWindow E K C I))) A (CueBatchIssue E I) where
  initial := (game.initial,some [])
  step current a := do
    let previous ← current.2
    let out ← game.step current.1 a
    match program.runTicks previous (read current.1 a out) (closed out.state) with
    | .ok next => return ⟨(out.state,some next),[]⟩
    | .error issue => return ⟨(out.state,none),[issue]⟩

/-- Absence of failure signals is equivalent to successful processing of
every batch from a reachable monitor state. -/
theorem watchBatches_valid :
    ReplayAudit.firstSignal.Valid (program.watchBatches game read closed) ↔
      ∀ s previous, (program.watchBatches game read closed).Reachable (s,some previous) →
        ∀ a out, game.step s a = some out →
          ∃ next, program.runTicks previous (read s a out) (closed out.state) = .ok next := by
  rw [ReplayAudit.firstSignal_valid]
  constructor
  · intro valid s previous seen a out step
    cases result : program.runTicks previous (read s a out) (closed out.state) with
    | ok next => exact ⟨next,rfl⟩
    | error issue =>
      have bad := valid _ seen a ⟨(out.state,none),[issue]⟩
        (by simp [watchBatches,step,result])
      contradiction
  · rintro valid ⟨s,state⟩ seen a out hit
    cases state with
    | none => simp [watchBatches] at hit
    | some previous =>
      cases step : game.step s a with
      | none => simp [watchBatches,step] at hit
      | some c =>
        obtain ⟨next,ok⟩ := valid s previous seen a c step
        simp [watchBatches,step,ok] at hit
        subst out
        rfl

end CueProgram
end Gamelib

namespace Gamelib

/-- Charge through the failing tick. An unfinished recording fails at the
batch boundary, including when the closing input advances no time. -/
def CueBatchIssue.elapsed {E I : Type} (issue : CueBatchIssue E I) (duration : Nat) : Nat :=
  match issue with
  | .tick index _ => index + 1
  | .unfinished _ => duration

namespace CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I) (game : System S A F) (read : S → A → Change S F → List (CueTick E K C I))
  (closed : S → Bool)

theorem elapsed_le {previous : List (CueWindow E K C I)} {ticks : List (CueTick E K C I)}
    {finish : Bool} {issue : CueBatchIssue E I}
    (bad : program.runTicks previous ticks finish = .error issue) :
    issue.elapsed ticks.length ≤ ticks.length := by
  cases issue with
  | unfinished => exact Nat.le_refl _
  | tick =>
    obtain ⟨prior,tick,rest,_,rfl,rfl,_,_⟩ := program.runTicks_failure bad
    simp [CueBatchIssue.elapsed]

private def failureFrom (s : S) (previous : List (CueWindow E K C I)) (paid : Nat) :
    List A → Option (Nat × CueBatchIssue E I)
  | [] => none
  | a :: rest => do
    let out ← game.step s a
    let ticks := read s a out
    match program.runTicks previous ticks (closed out.state) with
    | .ok next => failureFrom out.state next (paid + ticks.length) rest
    | .error issue =>
      if rest.isEmpty then some (paid + issue.elapsed ticks.length,issue) else none

/-- Return elapsed ticks and the diagnostic exactly when the final input
causes the first failure. A rejected input ends the recording. -/
def failureTime (path : List A) :=
  program.failureFrom game read closed game.initial [] 0 path

/-- A batch diagnostic occurs exactly when a prefix ends on that failure. -/
theorem diagnose_failureTime (path : List A) (issue : CueBatchIssue E I) :
    ReplayAudit.firstSignal.diagnose (program.watchBatches game read closed) path = some issue ↔
      ∃ prior amount, prior <+: path ∧
        program.failureTime game read closed prior = some (amount,issue) := by
  let m := program.watchBatches game read closed
  have aux (s : S) (prev : List (CueWindow E K C I)) (paid : Nat) (xs : List A) :
      m.firstInputIssue ReplayAudit.firstSignal.issue (s,some prev) xs = some issue ↔
        ∃ prior amount, prior <+: xs ∧
          program.failureFrom game read closed s prev paid prior = some (amount,issue) := by
    induction xs generalizing s prev paid with
    | nil => simp [System.firstInputIssue,failureFrom]
    | cons a rest ih =>
      have reduce :
          (∃ prior amount, prior <+: a :: rest ∧
            program.failureFrom game read closed s prev paid prior = some (amount,issue)) ↔
          ∃ tail amount, tail <+: rest ∧
            program.failureFrom game read closed s prev paid (a :: tail) = some (amount,issue) := by
        constructor
        · rintro ⟨prior,amount,pre,hit⟩
          rcases List.prefix_cons_iff.mp pre with rfl | ⟨tail,rfl,h⟩
          · contradiction
          exact ⟨tail,amount,h,hit⟩
        · rintro ⟨tail,amount,h,hit⟩
          exact ⟨a :: tail,amount,by simpa using h,hit⟩
      rw [reduce,System.firstInputIssue]
      cases step : game.step s a with
      | none => simp [m,watchBatches,step,ReplayAudit.issue,failureFrom]
      | some c =>
        cases outcome : program.runTicks prev (read s a c) (closed c.state) with
        | ok next =>
          simpa [m,watchBatches,step,outcome,ReplayAudit.issue,ReplayAudit.firstSignal,failureFrom]
            using ih c.state next (paid + (read s a c).length)
        | error err =>
          simp [m,watchBatches,step,outcome,ReplayAudit.issue,ReplayAudit.firstSignal,failureFrom]
          grind
  exact aux game.initial [] 0 path

-- Carry each transition's duration in its output so pricing never needs to
-- repeat the game step. Collapse all failures to a single terminal goal.
private def timedMonitor : System (Option (S × List (CueWindow E K C I))) A Nat where
  initial := some (game.initial,[])
  step current a := do
    let (s,previous) ← current
    let out ← game.step s a
    let ticks := read s a out
    match program.runTicks previous ticks (closed out.state) with
    | .ok next => return ⟨some (out.state,next),[ticks.length]⟩
    | .error issue => return ⟨none,[issue.elapsed ticks.length]⟩

private def duration {X : Type} (_ : X) (_ : A) (out : Change X Nat) :=
  out.signals.headD 0

private theorem timed_iff (s : S) (previous : List (CueWindow E K C I)) (paid : Nat)
    (path : List A) (amount : Nat) :
    (program.timedMonitor game read closed).pricedFrom duration (some (s,previous)) paid path =
      some (none,amount) ↔ ∃ issue, program.failureFrom game read closed s previous paid path =
        some (amount,issue) := by
  induction path generalizing s previous paid with
  | nil => simp [System.pricedFrom,failureFrom]
  | cons a rest ih =>
    cases step : game.step s a with
    | none => simp [System.pricedFrom,timedMonitor,failureFrom,step]
    | some out =>
      cases result : program.runTicks previous (read s a out) (closed out.state) with
      | ok next =>
        simpa [System.pricedFrom,timedMonitor,failureFrom,step,result,duration] using
          ih out.state next (paid + (read s a out).length)
      | error issue =>
        cases rest <;> simp [System.pricedFrom,timedMonitor,failureFrom,step,result,duration]

def FailsAt (actions path : List A) (amount : Nat) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧
    ∃ issue, program.failureTime game read closed path = some (amount,issue)

private theorem priced_failure (actions path : List A) (amount : Nat) :
    (program.timedMonitor game read closed).Priced duration actions Option.isNone path amount ↔
      program.FailsAt game read closed actions path amount := by
  simp [System.Priced,FailsAt,failureTime,← timed_iff,
    show (program.timedMonitor game read closed).initial = some (game.initial,[]) from rfl]

variable [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq K]
  [Hashable E] [Hashable K] [Hashable C] [Hashable I]

/-- Minimize elapsed ticks, including the failing tick. The limit caps
state expansions and does not bound the number of ticks or inputs. -/
def earliestIssue (actions : List A) (limit : Nat) :=
  (program.timedMonitor game read closed).cheapest duration actions Option.isNone limit

theorem earliestIssue_sound (actions : List A) (limit : Nat) :
    match program.earliestIssue game read closed actions limit with
    | .found d path => program.FailsAt game read closed actions path d ∧
      ∀ other n, program.FailsAt game read closed actions other n → d ≤ n
    | .unreachable => ∀ path n, ¬program.FailsAt game read closed actions path n
    | .cutoff lower => ∀ path n, program.FailsAt game read closed actions path n → lower ≤ n
    | .invalidCertificate => True := by
  let m := program.timedMonitor game read closed
  have spec := m.cheapest_sound duration actions Option.isNone limit
  unfold earliestIssue
  cases h : m.cheapest duration actions Option.isNone limit <;> rw [h] at spec
  · exact ⟨(program.priced_failure ..).mp spec.1,
      fun _ _ hit => spec.2 _ _ ((program.priced_failure ..).mpr hit)⟩
  · intro path n hit
    exact spec path ((m.reaches_iff_priced duration actions Option.isNone path).mpr
      ⟨n,(program.priced_failure ..).mpr hit⟩)
  · exact fun _ _ hit => spec _ _ ((program.priced_failure ..).mpr hit)
  · trivial

end CueProgram
end Gamelib
