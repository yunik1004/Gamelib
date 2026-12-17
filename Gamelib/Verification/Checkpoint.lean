import Gamelib.Simulation.Dynamics.Audit
import Gamelib.Simulation.Dynamics.Inspection
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Simulation.Checkpoint
import Gamelib.Verification.Branch.Issues

/-!
# Audit checkpoint restores

Check saved fields against the checkpoint and retained fields against the live state
after the game charges the retry. Each accepted input runs the underlying step once.
-/

namespace Gamelib.Checkpoint

inductive Issue (D R : Type) where
  | saved (expected actual : D)
  | retained (expected actual : R)
  deriving Repr, DecidableEq

variable {S D R A E : Type} [DecidableEq D] [DecidableEq R]
  (cp : Checkpoint S D) (read : S → R)

/-- Compare both projections, reporting the saved fields first if both checks fail. -/
def issues (saved : D) (live restored : S) : List (Issue D R) :=
  (if cp.capture restored = saved then [] else [.saved saved (cp.capture restored)]) ++
  (if read restored = read live then [] else [.retained (read live) (read restored)])

theorem issues_eq_nil_iff (saved : D) (live restored : S) :
    cp.issues read saved live restored = [] ↔
      cp.capture restored = saved ∧ read restored = read live := by
  simp [issues]

variable (game : System S A E) (mode : S → A → Change S E → Mode)

/-- Replace the game's signals with retry diagnostics, retaining the same state transitions. -/
def audit : System (S × D) A (Issue D R) where
  initial := cp.initial game.initial
  step x a := (game.step x.1 a).map fun out =>
    let decision := mode x.1 a out
    let next := (cp.apply x.2 decision out).state
    ⟨next, if decision = .retry then cp.issues read x.2 out.state next.1 else []⟩

/-- Auditing preserves rejection and both the live and saved state on every accepted trace. -/
theorem audit_endpoint (x : S × D) (xs : List A) :
    (cp.audit read game mode).endpoint x xs = (cp.system game mode).endpoint x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons a rest ih =>
    cases h : game.step x.1 a with
    | none => simp [System.endpoint,audit,system,h]
    | some out =>
      simpa only [System.endpoint,audit,system,h,Option.map_some] using
        ih (cp.apply x.2 (mode x.1 a out) out).state

/-- Inspect only the last input. Rejection anywhere gives none. An empty path,
a non-retry or a correct retry returns an empty report. -/
def diagnose (path : List A) : Option (List (Issue D R)) :=
  (cp.audit read game mode).inspectLast [] (fun _ _ out => out.signals) path

theorem diagnose_retry {prior : List A} {x : S × D} {a : A} {out : Change S E}
    (setup : (cp.system game mode).endpoint (cp.initial game.initial) prior = some x)
    (step : game.step x.1 a = some out) (retry : mode x.1 a out = .retry) :
    cp.diagnose read game mode (prior ++ [a]) =
      some (cp.issues read x.2 out.state (cp.restore out.state x.2)) := by
  have pre := (cp.audit_endpoint read game mode (cp.initial game.initial) prior).trans setup
  change (cp.audit read game mode).endpoint (cp.audit read game mode).initial prior = some x at pre
  simp [diagnose,System.inspectLast,List.getLast?_append,pre]
  simp [audit,step,retry,apply]

theorem diagnose_retry_clear {prior : List A} {x : S × D} {a : A} {out : Change S E}
    (setup : (cp.system game mode).endpoint (cp.initial game.initial) prior = some x)
    (step : game.step x.1 a = some out) (retry : mode x.1 a out = .retry) :
    cp.diagnose read game mode (prior ++ [a]) = some [] ↔
      cp.capture (cp.restore out.state x.2) = x.2 ∧
      read (cp.restore out.state x.2) = read out.state := by
  rw [cp.diagnose_retry read game mode setup step retry,Option.some.injEq,issues_eq_nil_iff]

variable [DecidableEq S] [Hashable S] [Hashable D] [DecidableEq A]

/-- Find a shortest accepted input sequence ending in a faulty retry. -/
def findFailure (actions : List A) (limit : Nat) : RouteResult A :=
  (cp.audit read game mode).findStepIssues (fun _ _ out => out.signals) actions limit

theorem findFailure_sound {actions : List A} {limit : Nat} {result : RouteResult A}
    (h : cp.findFailure read game mode actions limit = result) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ report, cp.diagnose read game mode path = some report ∧ report ≠ []) limit result :=
  (cp.audit read game mode).findStepIssues_sound (fun _ _ out => out.signals)
    (actions := actions) (limit := limit) h

/-- Derive the final retained record from the inputs alone. The trace must use
the searched actions. An unreachable result covers any length, a cutoff covers
the inclusive limit and a shortest failure covers all shorter traces. -/
theorem findFailure_record {actions path : List A} {limit : Nat}
    (bound : (cp.findFailure read game mode actions limit).ExcludesThrough limit path.length)
    (allowed : ∀ a ∈ path, a ∈ actions)
    (update : R → A → R)
    (advance : ∀ s a out, a ∈ actions → game.step s a = some out →
      read out.state = update (read s) a)
    {result : Change (S × D) E} (run : (cp.system game mode).replay path = some result) :
    read result.state.1 = path.foldl update (read game.initial) := by
  apply (cp.system game mode).run_record (fun y => read y.1) update run
  intro prior a rest y c split setup step
  obtain ⟨out,ok,rfl⟩ := (cp.step_eq_some game mode y a c).mp step
  have paid := advance y.1 a out (allowed a (by simp [split])) ok
  cases decision : mode y.1 a out with
  | save | keep => exact paid
  | retry =>
    suffices cp.issues read y.2 out.state (cp.restore out.state y.2) = [] from
      ((cp.issues_eq_nil_iff read _ _ _).mp this).2.trans paid
    by_cases empty : cp.issues read y.2 out.state (cp.restore out.state y.2) = []
    · exact empty
    exfalso
    have sound := cp.findFailure_sound read game mode (actions := actions) (limit := limit) rfl
    apply sound.excludes bound (xs := prior ++ [a]) (by simp [split])
    refine ⟨?_,_,cp.diagnose_retry read game mode setup ok decision,empty⟩
    intro b hb
    apply allowed
    simp [split]
    rcases List.mem_append.mp hb with left | right
    · exact Or.inl left
    · exact Or.inr (.inl (List.mem_singleton.mp right))

/-- With all enabled inputs covered, an unreachable result certifies both projections
on every retry from a reachable checkpoint state. -/
theorem findFailure_clear {actions : List A} {limit : Nat}
    (h : cp.findFailure read game mode actions limit = .unreachable)
    (covers : ∀ x, (cp.system game mode).Reachable x →
      ∀ a out, game.step x.1 a = some out → a ∈ actions)
    {x : S × D} (reachable : (cp.system game mode).Reachable x)
    {a : A} {out : Change S E} (step : game.step x.1 a = some out)
    (retry : mode x.1 a out = .retry) :
    cp.capture (cp.restore out.state x.2) = x.2 ∧
      read (cp.restore out.state x.2) = read out.state := by
  have covered : ∀ y, (cp.system game mode).Reachable y →
      ∀ b c, (cp.system game mode).step y b = some c → b ∈ actions := by
    intro y ry b c hc
    obtain ⟨raw,hr,_⟩ := (cp.step_eq_some game mode y b c).mp hc
    exact covers y ry b raw hr
  obtain ⟨xs,allowed,events,run⟩ := (cp.system game mode).covered_trace covered reachable
  have setup : (cp.system game mode).endpoint (cp.initial game.initial) xs = some x := by
    change (cp.system game mode).endpoint (cp.system game mode).initial xs = some x
    rw [System.endpoint_eq,run]
    rfl
  apply (cp.issues_eq_nil_iff read x.2 out.state (cp.restore out.state x.2)).mp
  by_cases ok : cp.issues read x.2 out.state (cp.restore out.state x.2) = []
  · exact ok
  exfalso
  apply cp.findFailure_sound read game mode h (xs ++ [a])
  refine ⟨?_,_,cp.diagnose_retry read game mode setup step retry,ok⟩
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact allowed b hb
  · cases List.mem_singleton.mp hb
    exact covers x reachable a out step

end Gamelib.Checkpoint
