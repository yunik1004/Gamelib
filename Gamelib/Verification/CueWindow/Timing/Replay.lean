import Gamelib.Verification.CueWindow.Monitor
import Gamelib.Verification.CostRoute.Replay
import Gamelib.Verification.Observation.Attempts

/-! Locate the first cue failure in a recording and measure elapsed ticks. -/

namespace Gamelib

/-- Position of a cue failure in an input recording. Both counts include
the failing input's contribution. The diagnostic keeps its local tick index. -/
structure TimedCueIssue (E I : Type) where
  inputs : Nat
  elapsed : Nat
  issue : CueBatchIssue E I
  deriving Repr, DecidableEq

namespace CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I) (game : System S A F) (read : S → A → Change S F → List (CueTick E K C I))
  (closed : S → Bool)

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
    match tick.check previous program with
    | none => scanTicks accept simultaneous (tick.retain previous program) rest finish (offset+1)
    | some problem =>
      let first := CueBatchIssue.tick offset problem
      let selected := if accept first then some first else if simultaneous then
        ((tick.issues previous program).map (.tick offset)).find? accept else none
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
    cases h : tick.check previous program with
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

private def firstFailureFrom (accept : CueBatchIssue E I → Bool) (simultaneous : Bool)
    (s : S) (previous : List (CueWindow E K C I)) (paid consumed : Nat) :
    List A → Option (TimedCueIssue E I)
  | [] => none
  | a :: rest => do
    let out ← game.step s a
    match program.scanTicks accept simultaneous previous (read s a out) (closed out.state) 0 with
    | .ok (elapsed,next) =>
      firstFailureFrom accept simultaneous out.state next (paid + elapsed) (consumed + 1) rest
    | .error (elapsed,selected) =>
      selected.map fun issue => ⟨consumed + 1,paid + elapsed,issue⟩

/-- Stop at the first failure even when the recording continues. Count accepted
inputs through the failing input, including pauses. A rejected input or an
unmatched first failure stops the scan with no result. -/
def firstFailureTime (path : List A) (accept : CueBatchIssue E I → Bool := fun _ => true)
    (simultaneous : Bool := false) :=
  program.firstFailureFrom game read closed accept simultaneous game.initial [] 0 0 path

/-- A timed issue identifies exactly the prefix accepted by failureTime. -/
theorem firstFailureTime_iff (path : List A) (accept : CueBatchIssue E I → Bool)
    (simultaneous : Bool) (hit : TimedCueIssue E I) :
    program.firstFailureTime game read closed path accept simultaneous = some hit ↔
      ∃ prior, prior <+: path ∧ hit.inputs = prior.length ∧
        program.failureTime game read closed prior accept simultaneous = some (hit.elapsed,hit.issue) := by
  have aux (s : S) (prev : List (CueWindow E K C I)) (paid used : Nat) (xs : List A) :
      program.firstFailureFrom game read closed accept simultaneous s prev paid used xs = some hit ↔
        ∃ prior, prior <+: xs ∧ hit.inputs = used + prior.length ∧
          program.failureFrom game read closed accept simultaneous s prev paid prior =
            some (hit.elapsed,hit.issue) := by
    induction xs generalizing s prev paid used with
    | nil => simp [firstFailureFrom,failureFrom]
    | cons a xs ih =>
      have reduce :
          (∃ prior, prior <+: a :: xs ∧ hit.inputs = used + prior.length ∧
            program.failureFrom game read closed accept simultaneous s prev paid prior =
              some (hit.elapsed,hit.issue)) ↔
          ∃ tail, tail <+: xs ∧ hit.inputs = used + 1 + tail.length ∧
            program.failureFrom game read closed accept simultaneous s prev paid (a :: tail) =
              some (hit.elapsed,hit.issue) := by
        constructor
        · rintro ⟨prior,pre,len,run⟩
          rcases List.prefix_cons_iff.mp pre with rfl | ⟨tail,rfl,h⟩
          · contradiction
          exact ⟨tail,h,by simp at len; omega,run⟩
        · rintro ⟨tail,h,len,run⟩
          exact ⟨a :: tail,by simpa using h,by simp; omega,run⟩
      rw [reduce]
      cases step : game.step s a with
      | none => simp [firstFailureFrom,failureFrom,step]
      | some out =>
        cases scan : program.scanTicks accept simultaneous prev (read s a out) (closed out.state) 0 with
        | ok next =>
          rcases next with ⟨elapsed,next⟩
          simpa [firstFailureFrom,failureFrom,step,scan] using ih out.state next (paid+elapsed) (used+1)
        | error err =>
          rcases err with ⟨elapsed,selected⟩
          cases selected <;> cases hit <;> simp [firstFailureFrom,failureFrom,step,scan] <;> grind
  simpa [firstFailureTime,failureTime] using aux game.initial [] 0 0 path

/-- Truncating the recording to the reported input count reproduces the failure. -/
theorem firstFailureTime_take {path : List A} {accept : CueBatchIssue E I → Bool}
    {simultaneous : Bool} {hit : TimedCueIssue E I}
    (found : program.firstFailureTime game read closed path accept simultaneous = some hit) :
    hit.inputs ≤ path.length ∧
      program.failureTime game read closed (path.take hit.inputs) accept simultaneous =
        some (hit.elapsed,hit.issue) := by
  obtain ⟨prior,pre,count,run⟩ := (program.firstFailureTime_iff game read closed ..).mp found
  obtain ⟨tail,rfl⟩ := pre
  simp [count,run]

/-- The default scan selects the first signal emitted by the batch monitor. -/
theorem firstFailureTime_issue (path : List A) :
    (program.firstFailureTime game read closed path).map TimedCueIssue.issue =
      (program.watchBatches game read closed).firstInputIssue
        (fun _ _ out => out.bind fun c => c.signals.head?) (game.initial,some []) path := by
  have aux (s : S) (prev : List (CueWindow E K C I)) (paid used : Nat) (xs : List A) :
      (program.firstFailureFrom game read closed (fun _ => true) false s prev paid used xs).map
        TimedCueIssue.issue =
      (program.watchBatches game read closed).firstInputIssue
        (fun _ _ out => out.bind fun c => c.signals.head?) (s,some prev) xs := by
    induction xs generalizing s prev paid used with
    | nil => rfl
    | cons a xs ih =>
      rw [firstFailureFrom,System.firstInputIssue]
      cases step : game.step s a with
      | none => simp [watchBatches,step]
      | some c =>
        cases outcome : program.runTicks prev (read s a c) (closed c.state) with
        | ok next =>
          simpa [watchBatches,step,scanTicks_eq,outcome] using
            ih c.state next (paid + (read s a c).length) (used+1)
        | error issue => simp [watchBatches,step,scanTicks_eq,outcome,selectIssue]
  exact aux game.initial [] 0 0 path

/-- Emit one elapsed tick count per accepted input. A selected first failure
enters the terminal state. An unmatched failure rejects the input. -/
def timedMonitor (accept : CueBatchIssue E I → Bool) (simultaneous : Bool) : System (Option (S × List (CueWindow E K C I))) A Nat where
  initial := some (game.initial,[])
  step current a := do
    let (s,previous) ← current
    let out ← game.step s a
    let ticks := read s a out
    match program.scanTicks accept simultaneous previous ticks (closed out.state) 0 with
    | .ok (elapsed,next) => return ⟨some (out.state,next),[elapsed]⟩
    | .error (elapsed,selected) => selected.map fun _ => ⟨none,[elapsed]⟩

/-- Read the elapsed ticks emitted by a timed monitor. -/
def monitorTicks {X : Type} (_ : X) (_ : A) (out : Change X Nat) :=
  out.signals.headD 0

private theorem timed_iff (accept : CueBatchIssue E I → Bool) (simultaneous : Bool)
    (s : S) (previous : List (CueWindow E K C I)) (paid : Nat)
    (path : List A) (amount : Nat) :
    (program.timedMonitor game read closed accept simultaneous).pricedFrom monitorTicks (some (s,previous)) paid path =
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
        simpa [System.pricedFrom,timedMonitor,failureFrom,scanTicks_eq,step,result,monitorTicks] using
          ih out.state next (paid + (read s a out).length)
      | error issue =>
        cases rest <;> cases pick : program.selectIssue previous (read s a out) (closed out.state) issue accept simultaneous <;>
          simp [System.pricedFrom,timedMonitor,failureFrom,scanTicks_eq,step,result,monitorTicks,pick] <;> grind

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

theorem timedMonitor_priced_iff (accept : CueBatchIssue E I → Bool) (simultaneous : Bool)
    (actions path : List A) (amount : Nat) :
    (program.timedMonitor game read closed accept simultaneous).Priced monitorTicks actions Option.isNone path amount ↔
      program.FailsAt game read closed actions path amount accept simultaneous := by
  simp [System.Priced,FailsAt,failureTime,timed_iff,
    show (program.timedMonitor game read closed accept simultaneous).initial = some (game.initial,[]) from rfl]

end CueProgram
end Gamelib
