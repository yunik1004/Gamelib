import Gamelib.Verification.LoopRoute
import Gamelib.Verification.Tradeoffs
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

private def duplicates : List E → List E
  | [] => []
  | i :: rest => if i ∈ rest then i :: duplicates rest else duplicates rest

private theorem duplicates_head (ids : List E) : (duplicates ids).head? = duplicate ids := by
  induction ids with
  | nil => rfl
  | cons i rest ih => by_cases h : i ∈ rest <;> simp [duplicates,duplicate,h,ih]

private theorem mem_duplicates (id : E) (ids : List E) :
    id ∈ duplicates ids ↔ 1 < ids.count id := by
  induction ids with
  | nil => simp [duplicates]
  | cons i rest ih =>
    by_cases eq : i = id
    · subst i
      by_cases h : id ∈ rest
      · simp [duplicates,h,List.count_pos_iff.mpr h]
      · simp [duplicates,h,ih,List.count_eq_zero_of_not_mem h]
    · by_cases h : i ∈ rest <;> simp [duplicates,h,ih,eq,Ne.symm eq]

private def activeIssues (active : List (CueWindow E K C I)) (closed : Bool) :
    List (CueTickIssue E I) :=
  let ids := active.map CueWindow.id
  let repeated := duplicates ids
  let orphans := tick.outputs.zipIdx.filter fun (c,_) => !ids.contains c.cause
  let unique := active.filter fun w => !repeated.contains w.id
  repeated.map CueTickIssue.duplicate ++
    orphans.map (fun (c,i) => .orphan i c.cause) ++
    unique.filterMap (checkWindow program closed)

/-- Report each repeated ID with a later occurrence, then orphan outputs
in source order and failed responses in window order. Skip responses whose
IDs are ambiguous because their outputs cannot be attributed uniquely. -/
def issues (closed : Bool := false) : List (CueTickIssue E I) :=
  tick.activeIssues program (tick.windows previous) closed

theorem issues_head (closed : Bool) :
    (tick.issues previous program closed).head? = tick.check previous program closed := by
  let ids := (tick.windows previous).map CueWindow.id
  unfold issues activeIssues check validate
  dsimp only
  rw [List.head?_append,List.head?_append,List.head?_map,duplicates_head,
    List.head?_map,List.head?_filter,List.head?_filterMap]
  cases h : duplicate ids with
  | some i => rfl
  | none =>
    have empty := List.head?_eq_none_iff.mp ((duplicates_head ids).trans h)
    dsimp [ids] at empty
    rw [empty]
    cases tick.outputs.zipIdx.find? (fun (c,_) => !ids.contains c.cause) <;> simp
    rw [List.filter_eq_self.mpr (by simp)]

theorem issues_empty_iff (closed : Bool) :
    tick.issues previous program closed = [] ↔ tick.check previous program closed = none := by
  rw [← List.head?_eq_none_iff,issues_head]

theorem duplicate_mem_issues (closed : Bool) (id : E) :
    .duplicate id ∈ tick.issues previous program closed ↔
      1 < ((tick.windows previous).map CueWindow.id).count id := by
  simp [issues,activeIssues,List.mem_filterMap,checkWindow,mem_duplicates]

theorem orphan_mem_issues (closed : Bool) (index : Nat) (id : E) :
    .orphan index id ∈ tick.issues previous program closed ↔
      (∃ c, tick.outputs[index]? = some c ∧ c.cause = id) ∧
        id ∉ (tick.windows previous).map CueWindow.id := by
  have indexed (a : Cue E C I) (i : Nat) : (a,i) ∈ tick.outputs.zipIdx ↔
      tick.outputs[i]? = some a := by
    simp [List.mem_iff_getElem?]
    grind
  simp [issues,activeIssues,List.mem_filterMap,checkWindow,indexed]
  grind

theorem response_mem_issues (closed : Bool) (id : E) (errors : List (CueIssue I)) :
    .response id errors ∈ tick.issues previous program closed ↔
      ((tick.windows previous).map CueWindow.id).count id ≤ 1 ∧ errors ≠ [] ∧
      ∃ w ∈ tick.windows previous, w.id = id ∧
        (w.plan program).recordingIssues ⟨w.age,w.trace,closed⟩ = errors := by
  simp [issues,activeIssues,List.mem_filterMap,checkWindow,mem_duplicates]
  grind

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

/-- Collect diagnostics at the first failing tick, or all outstanding IDs
when the batch closes cleanly with pending windows. -/
def firstIssues (previous : List (CueWindow E K C I)) (ticks : List (CueTick E K C I))
    (closed : Bool := false) (offset : Nat := 0) : List (CueBatchIssue E I) :=
  match ticks with
  | [] => if closed then previous.map (fun w => .unfinished w.id) else []
  | tick :: rest =>
    let active := tick.windows previous
    match tick.validate program active false with
    | some _ => (tick.activeIssues program active false).map (.tick offset)
    | none => firstIssues (active.filter (·.pending program)) rest closed (offset+1)

theorem firstIssues_head (previous : List (CueWindow E K C I)) (ticks : List (CueTick E K C I))
    (closed : Bool) (offset : Nat) :
    (program.firstIssues previous ticks closed offset).head? =
      match program.runTicks previous ticks closed offset with
      | .error issue => some issue
      | .ok _ => none := by
  induction ticks generalizing previous offset with
  | nil => cases closed <;> cases previous <;> rfl
  | cons tick rest ih =>
    rw [firstIssues,runTicks]
    cases h : tick.validate program (tick.windows previous) false with
    | none => exact ih _ _
    | some problem =>
      change ((tick.issues previous program).map (CueBatchIssue.tick offset)).head? = _
      simp [List.head?_map,CueTick.issues_head,CueTick.check,h]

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

private def selectIssue (previous : List (CueWindow E K C I)) (ticks : List (CueTick E K C I))
    (finish : Bool) (first : CueBatchIssue E I) (accept : CueBatchIssue E I → Bool)
    (simultaneous : Bool) (offset : Nat := 0) :=
  if accept first then some first
  else if simultaneous then (program.firstIssues previous ticks finish offset).find? accept
  else none

-- Carry the elapsed time through the scan. Only the failing tick needs
-- a full report when the first diagnostic does not match.
private def scanTicks (accept : CueBatchIssue E I → Bool) (simultaneous : Bool)
    (previous : List (CueWindow E K C I)) (ticks : List (CueTick E K C I))
    (finish : Bool) (offset : Nat) :
    Except (Nat × Option (CueBatchIssue E I)) (Nat × List (CueWindow E K C I)) :=
  match ticks with
  | [] =>
    match finish,previous with
    | true,w :: _ =>
      let first := CueBatchIssue.unfinished w.id
      let selected := if accept first then some first else if simultaneous then
        (previous.map (fun v => CueBatchIssue.unfinished v.id)).find? accept else none
      .error (offset,selected)
    | _,_ => .ok (offset,previous)
  | tick :: rest =>
    let active := tick.windows previous
    match tick.validate program active false with
    | none => scanTicks accept simultaneous (active.filter (·.pending program)) rest finish (offset+1)
    | some problem =>
      let first := CueBatchIssue.tick offset problem
      let selected := if accept first then some first else if simultaneous then
        ((tick.activeIssues program active false).map (.tick offset)).find? accept else none
      .error (offset+1,selected)

private theorem scanTicks_eq (accept : CueBatchIssue E I → Bool) (simultaneous : Bool)
    (previous : List (CueWindow E K C I)) (ticks : List (CueTick E K C I))
    (finish : Bool) (offset : Nat) :
    program.scanTicks accept simultaneous previous ticks finish offset =
      match program.runTicks previous ticks finish offset with
      | .ok next => .ok (offset + ticks.length,next)
      | .error first => .error (first.elapsed (offset + ticks.length),
          program.selectIssue previous ticks finish first accept simultaneous offset) := by
  induction ticks generalizing previous offset with
  | nil => cases finish <;> cases previous <;> rfl
  | cons tick rest ih =>
    rw [scanTicks,runTicks]
    cases h : tick.validate program (tick.windows previous) false with
    | none =>
      rw [ih]
      simp [selectIssue,firstIssues,h,Nat.add_assoc,Nat.add_comm 1]
    | some problem => simp [selectIssue,firstIssues,h,CueBatchIssue.elapsed]

private def failureFrom (accept : CueBatchIssue E I → Bool) (simultaneous : Bool)
    (s : S) (previous : List (CueWindow E K C I)) (paid : Nat) :
    List A → Option (Nat × CueBatchIssue E I)
  | [] => none
  | a :: rest => do
    let out ← game.step s a
    let ticks := read s a out
    match program.scanTicks accept simultaneous previous ticks (closed out.state) 0 with
    | .ok (elapsed,next) => failureFrom accept simultaneous out.state next (paid + elapsed) rest
    | .error (elapsed,selected) =>
      if rest.isEmpty then selected.map fun issue => (paid + elapsed,issue) else none

/-- Return elapsed ticks and the diagnostic exactly when the final input
causes the first failure. A rejected input ends the recording. With
simultaneous enabled, select the first matching diagnostic at that tick
or closing boundary. A later tick cannot supply a match. -/
def failureTime (path : List A) (accept : CueBatchIssue E I → Bool := fun _ => true)
    (simultaneous : Bool := false) :=
  program.failureFrom game read closed accept simultaneous game.initial [] 0 path

/-- Selecting another diagnostic preserves the elapsed time of the first failure. -/
theorem failureTime_selected (path : List A) (accept : CueBatchIssue E I → Bool)
    (simultaneous : Bool) {amount : Nat} {issue : CueBatchIssue E I}
    (hit : program.failureTime game read closed path accept simultaneous = some (amount,issue)) :
    accept issue ∧ ∃ first, program.failureTime game read closed path = some (amount,first) := by
  have aux (s : S) (prev : List (CueWindow E K C I)) (paid : Nat) (xs : List A)
      (found : program.failureFrom game read closed accept simultaneous s prev paid xs =
        some (amount,issue)) :
      accept issue ∧ ∃ first, program.failureFrom game read closed (fun _ => true) false
        s prev paid xs = some (amount,first) := by
    induction xs generalizing s prev paid with
    | nil => contradiction
    | cons a rest ih =>
      cases step : game.step s a with
      | none => simp [failureFrom,step] at found
      | some c =>
        cases outcome : program.runTicks prev (read s a c) (closed c.state) with
        | ok next =>
          simp [failureFrom,scanTicks_eq,step,outcome] at found ⊢
          exact ih _ _ _ found
        | error first =>
          cases rest <;> simp [failureFrom,scanTicks_eq,step,outcome,selectIssue] at found ⊢
          grind
  exact aux game.initial [] 0 path hit

/-- A batch diagnostic occurs exactly when a prefix ends on that failure. -/
theorem diagnose_failureTime (path : List A) (issue : CueBatchIssue E I) :
    ReplayAudit.firstSignal.diagnose (program.watchBatches game read closed) path = some issue ↔
      ∃ prior amount, prior <+: path ∧
        program.failureTime game read closed prior = some (amount,issue) := by
  let m := program.watchBatches game read closed
  have aux (s : S) (prev : List (CueWindow E K C I)) (paid : Nat) (xs : List A) :
      m.firstInputIssue ReplayAudit.firstSignal.issue (s,some prev) xs = some issue ↔
        ∃ prior amount, prior <+: xs ∧
          program.failureFrom game read closed (fun _ => true) false s prev paid prior = some (amount,issue) := by
    induction xs generalizing s prev paid with
    | nil => simp [System.firstInputIssue,failureFrom]
    | cons a rest ih =>
      have reduce :
          (∃ prior amount, prior <+: a :: rest ∧
            program.failureFrom game read closed (fun _ => true) false s prev paid prior = some (amount,issue)) ↔
          ∃ tail amount, tail <+: rest ∧
            program.failureFrom game read closed (fun _ => true) false s prev paid (a :: tail) = some (amount,issue) := by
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
          simpa [m,watchBatches,step,outcome,ReplayAudit.issue,ReplayAudit.firstSignal,failureFrom,scanTicks_eq]
            using ih c.state next (paid + (read s a c).length)
        | error err =>
          simp [m,watchBatches,step,outcome,ReplayAudit.issue,ReplayAudit.firstSignal,failureFrom,scanTicks_eq,selectIssue]
          grind
  exact aux game.initial [] 0 path

-- Carry each transition's duration in its output so pricing never needs to
-- repeat the game step. Only selected first failures reach the terminal goal.
private def timedMonitor (accept : CueBatchIssue E I → Bool) (simultaneous : Bool) : System (Option (S × List (CueWindow E K C I))) A Nat where
  initial := some (game.initial,[])
  step current a := do
    let (s,previous) ← current
    let out ← game.step s a
    let ticks := read s a out
    match program.scanTicks accept simultaneous previous ticks (closed out.state) 0 with
    | .ok (elapsed,next) => return ⟨some (out.state,next),[elapsed]⟩
    | .error (elapsed,selected) => selected.map fun _ => ⟨none,[elapsed]⟩

private def duration {X : Type} (_ : X) (_ : A) (out : Change X Nat) :=
  out.signals.headD 0

private theorem timed_iff (accept : CueBatchIssue E I → Bool) (simultaneous : Bool)
    (s : S) (previous : List (CueWindow E K C I)) (paid : Nat)
    (path : List A) (amount : Nat) :
    (program.timedMonitor game read closed accept simultaneous).pricedFrom duration (some (s,previous)) paid path =
      some (none,amount) ↔ ∃ issue, program.failureFrom game read closed accept simultaneous s previous paid path =
        some (amount,issue) := by
  induction path generalizing s previous paid with
  | nil => simp [System.pricedFrom,failureFrom]
  | cons a rest ih =>
    cases step : game.step s a with
    | none => simp [System.pricedFrom,timedMonitor,failureFrom,step]
    | some out =>
      cases result : program.runTicks previous (read s a out) (closed out.state) with
      | ok next =>
        simpa [System.pricedFrom,timedMonitor,failureFrom,scanTicks_eq,step,result,duration] using
          ih out.state next (paid + (read s a out).length)
      | error issue =>
        cases rest <;> cases pick : program.selectIssue previous (read s a out) (closed out.state) issue accept simultaneous <;>
          simp [System.pricedFrom,timedMonitor,failureFrom,scanTicks_eq,step,result,duration,pick] <;> grind

/-- The last input causes the first failure and the selected diagnostic
passes accept. The search never continues past a failed tick. -/
def FailsAt (actions path : List A) (amount : Nat)
    (accept : CueBatchIssue E I → Bool := fun _ => true) (simultaneous : Bool := false) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧
    ∃ issue, program.failureTime game read closed path accept simultaneous =
      some (amount,issue)

theorem failsAt_iff (actions path : List A) (amount : Nat)
    (accept : CueBatchIssue E I → Bool) :
    program.FailsAt game read closed actions path amount accept ↔
      (∀ a ∈ path, a ∈ actions) ∧ ∃ issue, accept issue ∧
        program.failureTime game read closed path = some (amount,issue) := by
  have aux (s : S) (prev : List (CueWindow E K C I)) (paid : Nat) (xs : List A) :
      program.failureFrom game read closed accept false s prev paid xs =
        (program.failureFrom game read closed (fun _ => true) false s prev paid xs).filter
          (fun pair => accept pair.2) := by
    induction xs generalizing s prev paid with
    | nil => rfl
    | cons a rest ih =>
      cases step : game.step s a with
      | none => simp [failureFrom,step]
      | some c =>
        cases outcome : program.runTicks prev (read s a c) (closed c.state) with
        | ok next => simp [failureFrom,scanTicks_eq,step,outcome,ih]
        | error issue =>
          cases rest <;> cases h : accept issue <;> simp [failureFrom,scanTicks_eq,step,outcome,selectIssue,h,Option.filter]
  simp [FailsAt,failureTime,aux,Option.filter_eq_some_iff,and_comm]

private theorem priced_failure (accept : CueBatchIssue E I → Bool) (simultaneous : Bool)
    (actions path : List A) (amount : Nat) :
    (program.timedMonitor game read closed accept simultaneous).Priced duration actions Option.isNone path amount ↔
      program.FailsAt game read closed actions path amount accept simultaneous := by
  simp [System.Priced,FailsAt,failureTime,timed_iff,
    show (program.timedMonitor game read closed accept simultaneous).initial = some (game.initial,[]) from rfl]

/-- Restrict the repeating part of a batch replay to open, tickless
transitions with at least one outstanding response window. -/
def stallStep (game : System S A F) (read : S → A → Change S F → List (CueTick E K C I))
    (closed : S → Bool) (current : S × Option (List (CueWindow E K C I))) (a : A)
    (_ : Change (S × Option (List (CueWindow E K C I))) (CueBatchIssue E I)) : Bool :=
  current.2.any (fun ws => !ws.isEmpty) &&
    (game.step current.1 a).any (fun c => !closed c.state && (read current.1 a c).isEmpty)

theorem stall_step_iff (s : S) (windows : List (CueWindow E K C I)) (a : A) (out) :
    ((program.watchBatches game read closed).loopSteps (stallStep game read closed)).step
      (s,some windows) a = some out ↔
    windows ≠ [] ∧ ∃ c, game.step s a = some c ∧ closed c.state = false ∧
      read s a c = [] ∧ out = ⟨(c.state,some windows),[]⟩ := by
  cases h : game.step s a with
  | none => simp [System.loopSteps,watchBatches,h]
  | some c =>
    cases finish : closed c.state <;> cases ticks : read s a c <;>
      simp [System.loopSteps,watchBatches,stallStep,h,finish,ticks,Option.filter,runTicks] <;> grind

variable [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq K]
  [Hashable E] [Hashable K] [Hashable C] [Hashable I]

/-- Find a repeatable pause while feedback deadlines are pending. -/
def findStall (actions : List A) (limit : Nat) :=
  (program.watchBatches game read closed).findLoop (stallStep game read closed) actions limit

theorem findStall_sound (actions : List A) (limit : Nat) :
    LoopResult.Spec ((program.watchBatches game read closed).Loops
      (stallStep game read closed) actions) limit (program.findStall game read closed actions limit) :=
  System.findLoop_sound ..

/-- Find the shortest replay exceeding a cap on consecutive tickless
inputs while feedback windows remain open. -/
def findStallOver (actions : List A) (cap limit : Nat) :=
  (program.watchBatches game read closed).findRunOver (stallStep game read closed) actions cap limit

theorem findStallOver_sound (actions : List A) (cap limit : Nat) :
    RouteResult.Spec ((program.watchBatches game read closed).ExceedsRun
      (stallStep game read closed) actions cap) limit
      (program.findStallOver game read closed actions cap limit) :=
  System.findRunOver_sound ..

/-- Maximize consecutive open, tickless inputs with pending windows.
A repeatable pause gives an unbounded result. -/
def longestStall (actions : List A) (limit : Nat) :=
  (program.watchBatches game read closed).longestRun (stallStep game read closed) actions limit

theorem longestStall_sound (actions : List A) (limit : Nat) :
    (program.watchBatches game read closed).RunSpec (stallStep game read closed) actions
      (program.longestStall game read closed actions limit) :=
  System.longestRun_sound ..

/-- Minimize elapsed ticks, including the failing tick. The limit caps
state expansions and does not bound the number of ticks or inputs.
Set simultaneous to search all diagnostics at the first failure. -/
def earliestIssue (actions : List A) (limit : Nat)
    (accept : CueBatchIssue E I → Bool := fun _ => true) (simultaneous : Bool := false) :=
  (program.timedMonitor game read closed accept simultaneous).cheapest duration actions Option.isNone limit

theorem earliestIssue_sound (actions : List A) (limit : Nat)
    (accept : CueBatchIssue E I → Bool := fun _ => true) (simultaneous : Bool := false) :
    match program.earliestIssue game read closed actions limit accept simultaneous with
    | .found d path => program.FailsAt game read closed actions path d accept simultaneous ∧
      ∀ other n, program.FailsAt game read closed actions other n accept simultaneous → d ≤ n
    | .unreachable => ∀ path n, ¬program.FailsAt game read closed actions path n accept simultaneous
    | .cutoff lower => ∀ path n, program.FailsAt game read closed actions path n accept simultaneous → lower ≤ n
    | .invalidCertificate => True := by
  let m := program.timedMonitor game read closed accept simultaneous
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

/-- Minimize time to failure using at most maxInputs accepted inputs.
A pause consumes one input even if it advances no ticks. -/
def earliestIssueWithin (actions : List A) (maxInputs limit : Nat)
    (accept : CueBatchIssue E I → Bool := fun _ => true) (simultaneous : Bool := false) :=
  (program.timedMonitor game read closed accept simultaneous).cheapestWithin duration (fun _ _ _ => 1)
    maxInputs actions Option.isNone limit

theorem earliestIssueWithin_sound (actions : List A) (maxInputs limit : Nat)
    (accept : CueBatchIssue E I → Bool := fun _ => true) (simultaneous : Bool := false) :
    match program.earliestIssueWithin game read closed actions maxInputs limit accept simultaneous with
    | .found d path => (program.FailsAt game read closed actions path d accept simultaneous ∧ path.length ≤ maxInputs) ∧
      ∀ other n, program.FailsAt game read closed actions other n accept simultaneous ∧ other.length ≤ maxInputs → d ≤ n
    | .unreachable => ∀ path n, ¬(program.FailsAt game read closed actions path n accept simultaneous ∧
        path.length ≤ maxInputs)
    | .cutoff lower => ∀ path n, program.FailsAt game read closed actions path n accept simultaneous ∧
        path.length ≤ maxInputs → lower ≤ n
    | .invalidCertificate => True := by
  let m := program.timedMonitor game read closed accept simultaneous
  have spec := m.cheapestWithin_sound duration (fun _ _ _ => 1) maxInputs actions Option.isNone limit
  unfold earliestIssueWithin
  cases h : m.cheapestWithin duration (fun _ _ _ => 1) maxInputs actions Option.isNone limit <;>
    rw [h] at spec <;> simp only [System.within_steps_iff,m,priced_failure] at spec ⊢ <;> exact spec

/-- Return one failing replay per nondominated pair of ticks and input count.
Use price for elapsed ticks and usage for the number of accepted inputs. -/
def issueTradeoffs (actions : List A) (limit : Nat)
    (accept : CueBatchIssue E I → Bool := fun _ => true) (simultaneous : Bool := false) :=
  (program.timedMonitor game read closed accept simultaneous).tradeoffs duration (fun _ _ _ => 1)
    actions Option.isNone limit

variable {actions : List A} {limit : Nat} {plans : List (Tradeoff A)}
  {accept : CueBatchIssue E I → Bool} {simultaneous : Bool}

theorem issueTradeoffs_sound
    (hit : program.issueTradeoffs game read closed actions limit accept simultaneous = .complete plans) :
    (∀ p ∈ plans, program.FailsAt game read closed actions p.path p.price accept simultaneous ∧
      p.usage = p.path.length) ∧
    (∀ path n, program.FailsAt game read closed actions path n accept simultaneous →
      ∃ p ∈ plans, p.price ≤ n ∧ p.usage ≤ path.length) ∧
    plans.Pairwise (fun x y => ¬x.dominates y ∧ ¬y.dominates x) := by
  let m := program.timedMonitor game read closed accept simultaneous
  have spec := m.tradeoffs_sound duration (fun _ _ _ => 1) actions Option.isNone hit
  refine ⟨?_,?_,spec.2.2⟩
  · intro p mem
    obtain ⟨paid,spent⟩ := spec.1 p mem
    exact ⟨(program.priced_failure ..).mp paid,((m.priced_one_iff ..).mp spent).2⟩
  · intro path n fail
    have paid := (program.priced_failure ..).mpr fail
    exact spec.2.1 path n path.length paid ((m.priced_one_iff ..).mpr
      ⟨(m.reaches_iff_priced duration ..).mpr ⟨_,paid⟩,rfl⟩)

/-- Every frontier replay uses the fewest inputs among selected failures that
happen no later. This also breaks ties in elapsed time for bestWithin. -/
theorem issueTradeoffs_shortest
    (hit : program.issueTradeoffs game read closed actions limit accept simultaneous = .complete plans)
    {p : Tradeoff A} (mem : p ∈ plans) {path : List A} {n : Nat}
    (fail : program.FailsAt game read closed actions path n accept simultaneous) (early : n ≤ p.price) :
    p.path.length ≤ path.length := by
  obtain ⟨valid,cover,pairs⟩ := program.issueTradeoffs_sound game read closed hit
  obtain ⟨q,mq,fast,short⟩ := cover path n fail
  have len := (valid p mem).2
  by_cases le : p.path.length ≤ path.length
  · exact le
  have eq := Pareto.eq_of_pairwise Tradeoff.dominates pairs mq mem
    (by simp [Tradeoff.dominates,Tradeoff.covers]; omega)
  subst q
  omega

/-- A complete frontier answers every input budget without another search. -/
theorem issueTradeoffs_bestWithin
    (hit : program.issueTradeoffs game read closed actions limit accept simultaneous = .complete plans)
    (maxInputs : Nat) :
    match Tradeoff.bestWithin plans maxInputs with
    | none => ∀ path n, ¬(program.FailsAt game read closed actions path n accept simultaneous ∧
        path.length ≤ maxInputs)
    | some p => p ∈ plans ∧
      (program.FailsAt game read closed actions p.path p.price accept simultaneous ∧ p.path.length ≤ maxInputs) ∧
      ∀ other n, program.FailsAt game read closed actions other n accept simultaneous ∧ other.length ≤ maxInputs →
        p.price ≤ n := by
  let m := program.timedMonitor game read closed accept simultaneous
  have spec := m.tradeoffs_sound duration (fun _ _ _ => 1) actions Option.isNone hit
  have best := System.FrontierSpec.bestWithin _ _ _ _ _ spec maxInputs
  cases h : Tradeoff.bestWithin plans maxInputs <;> rw [h] at best <;>
    simp only [System.within_steps_iff,m,priced_failure] at best ⊢ <;> exact best

end CueProgram
end Gamelib
