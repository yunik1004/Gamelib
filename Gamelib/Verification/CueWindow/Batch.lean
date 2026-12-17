import Gamelib.Verification.CueWindow.Tick

/-! Process successive batches and report all diagnostics at the first failure. -/

namespace Gamelib

inductive CueBatchIssue (E I : Type) where
  | tick (index : Nat) (problem : CueTickIssue E I)
  | unfinished (id : E)
  deriving Repr, DecidableEq

/-- Charge through the failing tick. An unfinished recording fails at the
batch boundary, including when the closing input advances no time. -/
def CueBatchIssue.elapsed {E I : Type} (issue : CueBatchIssue E I) (duration : Nat) : Nat :=
  match issue with
  | .tick index _ => index + 1
  | .unfinished _ => duration

namespace CueProgram
variable {E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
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
    match tick.check previous program with
    | some problem => .error (.tick offset problem)
    | none => runTicks (tick.retain previous program) rest closed (offset+1)

/-- Collect diagnostics at the first failing tick, or all outstanding IDs
when the batch closes cleanly with pending windows. -/
def firstIssues (previous : List (CueWindow E K C I)) (ticks : List (CueTick E K C I))
    (closed : Bool := false) (offset : Nat := 0) : List (CueBatchIssue E I) :=
  match ticks with
  | [] => if closed then previous.map (fun w => .unfinished w.id) else []
  | tick :: rest =>
    match tick.check previous program with
    | some _ => (tick.issues previous program).map (.tick offset)
    | none => firstIssues (tick.retain previous program) rest closed (offset+1)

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
    cases h : tick.check previous program with
    | none => exact ih _ _
    | some problem =>
      change ((tick.issues previous program).map (CueBatchIssue.tick offset)).head? = _
      simp [List.head?_map,CueTick.issues_head,h]

theorem runTicks_cons (previous : List (CueWindow E K C I)) (tick : CueTick E K C I)
    (rest : List (CueTick E K C I)) (closed : Bool) (offset : Nat) :
    program.runTicks previous (tick :: rest) closed offset =
      match tick.check previous program with
      | some problem => .error (.tick offset problem)
      | none => program.runTicks (tick.retain previous program) rest closed (offset+1) := by
  rw [runTicks]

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

/-- A batch has no diagnostics exactly when processing returns the next windows. -/
theorem firstIssues_empty_iff (previous : List (CueWindow E K C I))
    (ticks : List (CueTick E K C I)) (closed : Bool) (offset : Nat) :
    program.firstIssues previous ticks closed offset = [] ↔
      ∃ next, program.runTicks previous ticks closed offset = .ok next := by
  rw [← List.head?_eq_none_iff,firstIssues_head]
  cases program.runTicks previous ticks closed offset <;> simp

/-- Splitting an open prefix preserves every diagnostic and its order. Close only
the final batch so a boundary cannot create an unfinished response. -/
theorem firstIssues_append (previous : List (CueWindow E K C I))
    (xs ys : List (CueTick E K C I)) (closed : Bool) (offset : Nat) :
    program.firstIssues previous (xs ++ ys) closed offset =
      match program.runTicks previous xs false offset with
      | .error _ => program.firstIssues previous xs false offset
      | .ok next => program.firstIssues next ys closed (offset + xs.length) := by
  induction xs generalizing previous offset with
  | nil => simp [runTicks]
  | cons tick rest ih =>
    rw [List.cons_append,firstIssues,firstIssues,runTicks_cons]
    cases tick.check previous program <;> simp [ih,Nat.add_assoc,Nat.add_comm 1]

/-- Closing after a successful open batch reports precisely the pending IDs. -/
theorem firstIssues_closed {previous next : List (CueWindow E K C I)}
    {ticks : List (CueTick E K C I)} {offset : Nat}
    (ok : program.runTicks previous ticks false offset = .ok next) :
    program.firstIssues previous ticks true offset =
      next.map (fun w => .unfinished w.id) := by
  have split := program.firstIssues_append previous ticks [] true offset
  simpa [ok,firstIssues] using split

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

theorem elapsed_le {previous : List (CueWindow E K C I)} {ticks : List (CueTick E K C I)}
    {finish : Bool} {issue : CueBatchIssue E I}
    (bad : program.runTicks previous ticks finish = .error issue) :
    issue.elapsed ticks.length ≤ ticks.length := by
  cases issue with
  | unfinished => exact Nat.le_refl _
  | tick =>
    obtain ⟨prior,tick,rest,_,rfl,rfl,_,_⟩ := program.runTicks_failure bad
    simp [CueBatchIssue.elapsed]

end CueProgram
end Gamelib
