import Gamelib.Presentation.Feedback
import Gamelib.Verification.ReplayAudit

namespace Gamelib

/-- The clock marks the last fully recorded tick. -/
structure CueRecording (E C I : Type) where
  through : Nat
  trace : Timeline Nat (Cue E C I)
  closed : Bool := false
  deriving Repr, DecidableEq

inductive RecordingIssue (I : Type) where
  | clock (previous current : Nat)
  | changedAfterClose
  | backdated (tick : Nat)
  | traceMismatch
  | cues (issues : List (CueIssue I))
  deriving Repr, DecidableEq

namespace CuePlan
variable {S A F E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I) (read : S → CueRecording E C I)
  (emit : F → Timeline Nat (Cue E C I))

def recordingIssues (r : CueRecording E C I) :=
  if r.closed then plan.issues r.through r.trace else plan.liveIssues r.through r.trace

private def report (r : CueRecording E C I) : Option (RecordingIssue I) :=
  let problems := plan.recordingIssues r
  if problems.isEmpty then none else some (.cues problems)

private theorem report_none (r : CueRecording E C I) :
    plan.report r = none ↔ plan.recordingIssues r = [] := by
  simp [report]

/-- A recording may advance by several ticks in one input. New cues
belong strictly after the previous completed tick. -/
def inspectChange (before after : CueRecording E C I) (fresh : Timeline Nat (Cue E C I)) :
    Option (RecordingIssue I) :=
  if after.through < before.through then some (.clock before.through after.through)
  else if before.closed && before != after then some .changedAfterClose
  else match fresh.find? (fun c => c.atTime ≤ before.through) with
    | some c => some (.backdated c.atTime)
    | none =>
      if after.trace = before.trace ++ fresh then plan.report after else some .traceMismatch

theorem inspectChange_iff (before after : CueRecording E C I) (fresh : Timeline Nat (Cue E C I)) :
    plan.inspectChange before after fresh = none ↔
      before.through ≤ after.through ∧ (before.closed → before = after) ∧
      (∀ c ∈ fresh, before.through < c.atTime) ∧ after.trace = before.trace ++ fresh ∧
      plan.recordingIssues after = [] := by
  unfold inspectChange
  have clean : fresh.find? (fun c => c.atTime ≤ before.through) = none ↔
      ∀ c ∈ fresh, before.through < c.atTime := by simp [List.find?_eq_none]
  rw [← clean]
  split
  · simp; omega
  split
  · simp_all
  split
  · rename_i c eq
    simp only [eq,reduceCtorEq,false_and,and_false]
  split <;> simp_all [report_none] <;> grind

/-- Validate each reachable recording against the plan and the actual
signals emitted by the accepted transition. -/
def replayAudit : ReplayAudit S A F (RecordingIssue I) where
  initial s := plan.report (read s)
  step s _ out := plan.inspectChange (read s) (read out.state) (out.signals.flatMap emit)

variable (game : System S A F)

theorem recording_clean (valid : (plan.replayAudit read emit).Valid game)
    {s : S} (seen : game.Reachable s) : plan.recordingIssues (read s) = [] := by
  cases seen with
  | start => exact (plan.report_none _).mp valid.1
  | next prev step =>
    exact ((plan.inspectChange_iff _ _ _).mp (valid.2 _ prev _ _ step)).2.2.2.2

private theorem replay_projection {X : Type} (history : S → List X) (project : F → List X)
    (extendsTrace : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
      history out.state = history s ++ out.signals.flatMap project)
    {path : List A} {out : Change S F} (run : game.replay path = some out) :
    history out.state = history game.initial ++ out.signals.flatMap project := by
  have aux (s : S) (seen : game.Reachable s) (xs : List A) (c : Change S F)
      (hit : game.runFrom s xs = some c) :
      history c.state = history s ++ c.signals.flatMap project := by
    induction xs generalizing s c with
    | nil => simp [System.runFrom] at hit; subst c; simp
    | cons a rest ih =>
      cases step : game.step s a with
      | none => simp [System.runFrom,step] at hit
      | some next =>
        cases tail : game.runFrom next.state rest with
        | none => simp [System.runFrom,step,tail] at hit
        | some last =>
          simp [System.runFrom,step,tail] at hit
          subst c
          have eq := extendsTrace s seen a next step
          simp [ih _ (.next seen step) _ tail,eq]
  exact aux _ .start path out run

theorem recording_trace (valid : (plan.replayAudit read emit).Valid game)
    {path : List A} {out : Change S F} (run : game.replay path = some out) :
    (read out.state).trace = (read game.initial).trace ++ out.signals.flatMap emit := by
  apply replay_projection game (fun s => (read s).trace) emit _ run
  intro s seen a next step
  exact ((plan.inspectChange_iff _ _ _).mp (valid.2 s seen a next step)).2.2.2.1

/-- Closing a valid recording certifies the opening trace and all subsequent
emissions against every declared count, channel and timing rule. -/
theorem closed_accepts (valid : (plan.replayAudit read emit).Valid game)
    {path : List A} {out : Change S F} (run : game.replay path = some out)
    (closed : (read out.state).closed) :
    plan.accepts (read out.state).through ((read game.initial).trace ++ out.signals.flatMap emit) := by
  rw [← plan.recording_trace read emit game valid run,← issues_iff]
  have clear := plan.recording_clean read emit game valid (game.run_reachable .start (actions := path) run)
  simpa [recordingIssues,closed] using clear

end CuePlan
end Gamelib

namespace Gamelib

/-- One channel's response to a trigger kind. -/
structure CueResponse (C I : Type) where
  channel : C
  variants : List I
  delay : Interval Nat
  count : Interval Nat

/-- Choose response rules by trigger kind. Each occurrence supplies its own ID. -/
structure CueProgram (K C I : Type) where
  catalog : Catalog I C
  responses : K → List (CueResponse C I)

structure CueSession (E K C I : Type) where
  triggers : Timeline Nat (E × K)
  recording : CueRecording E C I
  deriving Repr, DecidableEq

inductive CueSessionIssue (E I : Type) where
  | duplicate (id : E)
  | future (id : E)
  | backdated (id : E)
  | triggerMismatch
  | feedback (issue : RecordingIssue I)
  deriving Repr, DecidableEq

/-- Rule failures refer to the expected trigger. Output failures refer to the
cause claimed by the output, which may be absent from the trigger stream. -/
def CueIssue.cause? {I E : Type} (issue : CueIssue I)
    (rule output : Nat → Option E) : Option E :=
  match issue with
  | .variant i .. | .noVariants i | .unfinished i _ | .count i _ => rule i
  | .future i | .binding i _ | .unexpected i => output i

/-- Resolve a batch of diagnostics against the plan and trace that produced it.
Keep invalid indices as missing causes instead of dropping their diagnostics. -/
def CuePlan.locate {E C I : Type} (plan : CuePlan E C I)
    (trace : Timeline Nat (Cue E C I)) (issues : List (CueIssue I)) :=
  let rules := plan.rules.toArray
  let outputs := trace.toArray
  issues.map fun issue => (issue,issue.cause?
    (fun i => rules[i]?.map (·.trigger.event))
    (fun i => outputs[i]?.map (·.event.cause)))

theorem CuePlan.locate_eq {E C I : Type} (plan : CuePlan E C I)
    (trace : Timeline Nat (Cue E C I)) (issues : List (CueIssue I)) :
    plan.locate trace issues = issues.map fun issue => (issue,issue.cause?
      (fun i => plan.rules[i]?.map (·.trigger.event))
      (fun i => trace[i]?.map (·.event.cause))) := by
  simp [locate]

namespace CueProgram
variable {E K C I S A F : Type} (program : CueProgram K C I)

/-- Bind responses to the actual occurrence ID and tick, in trigger order. -/
def plan (triggers : Timeline Nat (E × K)) : CuePlan E C I where
  catalog := program.catalog
  rules := triggers.flatMap fun t =>
    (program.responses t.event.2).map fun r =>
      ⟨⟨t.atTime,t.event.1⟩,r.channel,r.variants,r.delay,r.count⟩

/-- Number signals before selection. The ID is the position in the unfiltered
stream, even if several signals have the same kind and timestamp. -/
def occurrences (select : F → Option K) (signals : Timeline Nat F) (start := 0) :
    Timeline Nat (Nat × K) :=
  (signals.zipIdx start).filterMap fun (s,i) =>
    (select s.event).map fun k => ⟨s.atTime,i,k⟩

theorem occurrences_append (select : F → Option K) (xs ys : Timeline Nat F) (start : Nat) :
    occurrences select (xs ++ ys) start =
      occurrences select xs start ++ occurrences select ys (start + xs.length) := by
  simp only [occurrences,List.zipIdx_append,List.filterMap_append]

theorem mem_occurrences (select : F → Option K) (signals : Timeline Nat F)
    (start t id : Nat) (kind : K) :
    ⟨t,id,kind⟩ ∈ occurrences select signals start ↔
      start ≤ id ∧ ∃ event, signals[id-start]? = some ⟨t,event⟩ ∧ select event = some kind := by
  simp only [occurrences,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_le_and_getElem?_sub,
    Option.map_eq_some_iff,Timed.mk.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨time,event⟩,i,⟨le,atIndex⟩,k,ok,rfl,rfl,rfl⟩
    exact ⟨le,event,atIndex,ok⟩
  · rintro ⟨le,event,h,ok⟩
    exact ⟨⟨t,event⟩,id,⟨le,h⟩,kind,ok,rfl,rfl,rfl⟩

theorem occurrences_ordered (select : F → Option K) (signals : Timeline Nat F) (start : Nat) :
    ((occurrences select signals start).map (·.event.1)).Pairwise (· < ·) := by
  induction signals generalizing start with
  | nil => simp [occurrences]
  | cons s ss ih =>
    rw [show s :: ss = [s] ++ ss from rfl,occurrences_append,List.map_append]
    have small : ∀ i ∈ (occurrences select ss (start+1)).map (·.event.1), start < i := by
      intro i h
      obtain ⟨⟨t,j,k⟩,mem,rfl⟩ := List.mem_map.mp h
      exact ((mem_occurrences select ss (start+1) t j k).mp mem).1
    have one : (occurrences select [s] start).map (·.event.1) =
        if (select s.event).isSome then [start] else [] := by
      cases h : select s.event <;> simp [occurrences,List.zipIdx_cons,h]
    rw [one]
    split
    · exact List.pairwise_cons.mpr ⟨small,ih _⟩
    · exact ih _

/-- Generate cue rules whose trigger IDs refer to the original signal stream. -/
def planSignals (select : F → Option K) (signals : Timeline Nat F) (start := 0) :=
  program.plan (occurrences select signals start)

theorem planSignals_append (select : F → Option K) (xs ys : Timeline Nat F) (start : Nat) :
    (program.planSignals select (xs ++ ys) start).rules =
      (program.planSignals select xs start).rules ++
      (program.planSignals select ys (start + xs.length)).rules := by
  simp only [planSignals,occurrences_append,plan,List.flatMap_append]

variable [DecidableEq E] [DecidableEq C] [DecidableEq I]

private def triggersIssue (through : Nat) : Timeline Nat (E × K) → Option (CueSessionIssue E I)
  | [] => none
  | t :: rest =>
    if through < t.atTime then some (.future t.event.1)
    else if rest.any (fun other => other.event.1 == t.event.1) then some (.duplicate t.event.1)
    else triggersIssue through rest

omit [DecidableEq I] in
private theorem triggers_ok (through : Nat) (ts : Timeline Nat (E × K)) :
    triggersIssue (I := I) through ts = none ↔
      (ts.map (fun t => t.event.1)).Nodup ∧ ∀ t ∈ ts, t.atTime ≤ through := by
  induction ts with
  | nil => simp [triggersIssue]
  | cons t rest ih =>
    simp [triggersIssue,List.any_eq_true,List.mem_map]
    split
    · simp; intros; omega
    split <;> simp_all <;> grind

def issues (session : CueSession E K C I) : Option (CueSessionIssue E I) :=
  (triggersIssue session.recording.through session.triggers).orElse fun _ =>
    ((program.plan session.triggers).report session.recording).map .feedback

variable [DecidableEq K]

def inspectChange (before after : CueSession E K C I) (newTriggers : Timeline Nat (E × K))
    (outputs : Timeline Nat (Cue E C I)) : Option (CueSessionIssue E I) :=
  if after.triggers != before.triggers ++ newTriggers then some .triggerMismatch
  else match newTriggers.find? (fun t => t.atTime ≤ before.recording.through) with
    | some t => some (.backdated t.event.1)
    | none => (triggersIssue after.recording.through after.triggers).orElse fun _ =>
      ((program.plan after.triggers).inspectChange before.recording after.recording outputs).map
        .feedback

variable (read : S → CueSession E K C I) (trigger : F → Timeline Nat (E × K))
  (emit : F → Timeline Nat (Cue E C I))

def replayAudit : ReplayAudit S A F (CueSessionIssue E I) where
  initial s := program.issues (read s)
  step s _ out := program.inspectChange (read s) (read out.state)
    (out.signals.flatMap trigger) (out.signals.flatMap emit)

omit [DecidableEq K] in
theorem issues_iff (session : CueSession E K C I) :
    program.issues session = none ↔
      (session.triggers.map (fun t => t.event.1)).Nodup ∧
      (∀ t ∈ session.triggers, t.atTime ≤ session.recording.through) ∧
      (program.plan session.triggers).recordingIssues session.recording = [] := by
  rw [← and_assoc,← triggers_ok (I := I),← CuePlan.report_none]
  unfold issues
  cases triggersIssue (I := I) session.recording.through session.triggers <;> simp

theorem inspectChange_iff (before after : CueSession E K C I) (newTriggers : Timeline Nat (E × K))
    (outputs : Timeline Nat (Cue E C I)) :
    program.inspectChange before after newTriggers outputs = none ↔
      after.triggers = before.triggers ++ newTriggers ∧
      (∀ t ∈ newTriggers, before.recording.through < t.atTime) ∧
      program.issues after = none ∧
      (program.plan after.triggers).inspectChange before.recording after.recording outputs = none := by
  have fresh : newTriggers.find? (fun t => t.atTime ≤ before.recording.through) = none ↔
      ∀ t ∈ newTriggers, before.recording.through < t.atTime := by simp [List.find?_eq_none]
  rw [← fresh,issues_iff,← and_assoc (a := (after.triggers.map (fun t => t.event.1)).Nodup),
    ← triggers_ok (I := I)]
  unfold inspectChange
  split
  · simp_all
  rename_i same
  have eq : after.triggers = before.triggers ++ newTriggers := by simpa using same
  split
  · rename_i t h
    simp only [h,reduceCtorEq,false_and,and_false]
  · rename_i h
    cases g : triggersIssue (I := I) after.recording.through after.triggers <;>
      simp only [h,Option.orElse,Option.map_eq_none_iff,CuePlan.inspectChange_iff] <;> grind

variable (game : System S A F)

theorem session_clean (valid : (program.replayAudit read trigger emit).Valid game)
    {s : S} (seen : game.Reachable s) : program.issues (read s) = none := by
  cases seen with
  | start => exact valid.1
  | next prev step =>
    exact ((program.inspectChange_iff _ _ _ _).mp (valid.2 _ prev _ _ step)).2.2.1

theorem session_trace (valid : (program.replayAudit read trigger emit).Valid game)
    {path : List A} {out : Change S F} (run : game.replay path = some out) :
    (read out.state).triggers = (read game.initial).triggers ++ out.signals.flatMap trigger ∧
    (read out.state).recording.trace =
      (read game.initial).recording.trace ++ out.signals.flatMap emit := by
  constructor
  · apply CuePlan.replay_projection game (fun s => (read s).triggers) trigger _ run
    intro s seen a next step
    exact ((program.inspectChange_iff _ _ _ _).mp (valid.2 s seen a next step)).1
  · apply CuePlan.replay_projection game (fun s => (read s).recording.trace) emit _ run
    intro s seen a next step
    have check := ((program.inspectChange_iff _ _ _ _).mp (valid.2 s seen a next step)).2.2.2
    exact ((CuePlan.inspectChange_iff _ _ _ _).mp check).2.2.2.1

/-- A closed replay has distinct trigger IDs and satisfies exactly the
response plan generated from the opening triggers and emitted occurrences. -/
theorem closed_accepts (valid : (program.replayAudit read trigger emit).Valid game)
    {path : List A} {out : Change S F} (run : game.replay path = some out)
    (closed : (read out.state).recording.closed) :
    let ts := (read game.initial).triggers ++ out.signals.flatMap trigger
    (ts.map (fun t => t.event.1)).Nodup ∧
      (program.plan ts).accepts (read out.state).recording.through
        ((read game.initial).recording.trace ++ out.signals.flatMap emit) := by
  obtain ⟨events,cues⟩ := program.session_trace read trigger emit game valid run
  have clear := program.session_clean read trigger emit game valid
    (game.run_reachable .start (actions := path) run)
  obtain ⟨unique,_,ok⟩ := (program.issues_iff _).mp clear
  simp only [← events,← cues]
  exact ⟨unique,by simpa [CuePlan.recordingIssues,closed,CuePlan.issues_iff] using ok⟩

end CueProgram
end Gamelib
