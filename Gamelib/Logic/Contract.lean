import Gamelib.Core.Foundation.Checks
import Gamelib.Simulation.Dynamics.Basic

/-! Check transition rules during replay and report the first failing action. -/

namespace Gamelib

/-- Check an action against its initial state, final state and emitted events. -/
structure Contract (State Action Event : Type) where
  label : String
  test : State → Action → Change State Event → Bool

namespace Contract
variable {S A E : Type}

/-- Require the contract on every successful step, including steps from unreachable states. -/
def requirement (c : Contract S A E) : Requirement (System S A E) :=
  ⟨c.label,fun m => ∀ s a out, m.step s a = some out → c.test s a out = true⟩

/-- Apply the test only when the pre-step state and action satisfy `guard`. -/
def whenAction (c : Contract S A E) (guard : S → A → Bool) : Contract S A E :=
  ⟨c.label,fun s a out => !guard s a || c.test s a out⟩

/-- Pass the values before and after the step to `rel`, in that order. -/
def compareBy {V : Type} (name : String) (read : S → V) (rel : V → V → Bool) :
    Contract S A E :=
  ⟨name,fun s _ out => rel (read s) (read out.state)⟩

/-- Allow the value to stay unchanged or increase. -/
def nondecreasing (name : String) (read : S → Nat) : Contract S A E :=
  compareBy name read (· ≤ ·)

/-- Allow decreases and increases up to and including `bound`. -/
def increasesByAtMost (name : String) (read : S → Nat) (bound : Nat) : Contract S A E :=
  compareBy name read (fun old new => new ≤ old + bound)

/-- Require exactly `count` matching signals in this step, counting duplicates. -/
def emits (name : String) (accept : E → Bool) (count : Nat) : Contract S A E :=
  ⟨name,fun _ _ out => (out.signals.filter accept).length == count⟩

/-- Require equal values before and after the step. -/
def preserves {V : Type} [DecidableEq V] (name : String) (read : S → V) : Contract S A E :=
  compareBy name read (fun x y => decide (x = y))

end Contract

/-- A rejected action has no outcome and no violations. For a successful step
that fails a contract, keep the outcome and all failing labels in rule order,
including duplicates. -/
structure Failure (S A E : Type) where
  index : Nat
  before : S
  action : A
  outcome : Option (Change S E)
  violations : List String
  deriving Repr

namespace System
variable {S A E : Type} (m : System S A E)

/-- Replay from `s`, numbering the first action `index`. Stop at the first rejection
or contract violation. On success, return the final state and signals in replay order. -/
def monitorFrom (rules : List (Contract S A E)) (index : Nat) (s : S) :
    List A → Except (Failure S A E) (Change S E)
  | [] => .ok ⟨s,[]⟩
  | a :: rest => do
    let some out := m.step s a | throw ⟨index,s,a,none,[]⟩
    let errors := (rules.filter fun r => !r.test s a out).map Contract.label
    unless errors.isEmpty do throw ⟨index,s,a,some out,errors⟩
    let tail ← monitorFrom rules (index+1) out.state rest
    return ⟨tail.state,out.signals ++ tail.signals⟩

/-- Number the first action `i`. Fold signals from each passing step into `value`
in emission order. Stop at the first failure and return the summary of the passing prefix. -/
def monitorFoldFrom {V : Type} (rules : List (Contract S A E)) (update : V → E → V)
    (i : Nat) (s : S) (value : V) : List A → Except (Failure S A E × V) (S × V)
  | [] => .ok (s,value)
  | a :: rest =>
    match m.step s a with
    | none => .error (⟨i,s,a,none,[]⟩,value)
    | some out =>
      let errors := (rules.filter fun r => !r.test s a out).map Contract.label
      if errors.isEmpty then
        monitorFoldFrom rules update (i+1) out.state (out.signals.foldl update value) rest
      else .error (⟨i,s,a,some out,errors⟩,value)

/-- Fold signals from the initial state with one-based action indices. -/
def monitorFold {V : Type} (rules : List (Contract S A E)) (update : V → E → V)
    (value : V) := m.monitorFoldFrom rules update 1 m.initial value

theorem monitorFoldFrom_eq {V : Type} (rules : List (Contract S A E)) (update : V → E → V)
    (i : Nat) (s : S) (value : V) (path : List A) :
    (m.monitorFoldFrom rules update i s value path).mapError Prod.fst =
      (m.monitorFrom rules i s path).map (fun c => (c.state,c.signals.foldl update value)) := by
  induction path generalizing i s value with
  | nil => rfl
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [monitorFoldFrom,monitorFrom,step,throw]; rfl
    | some c =>
      simp [monitorFoldFrom,monitorFrom,step]
      split
      · rw [ih]
        cases m.monitorFrom rules (i+1) c.state rest <;>
          simp [Functor.map,Except.map,List.foldl_append]
      · rfl

theorem monitorFoldFrom_append {V : Type} (rules : List (Contract S A E)) (update : V → E → V)
    (i : Nat) (s : S) (value : V) (xs ys : List A) :
    m.monitorFoldFrom rules update i s value (xs ++ ys) =
      (m.monitorFoldFrom rules update i s value xs).bind fun (t,v) =>
        m.monitorFoldFrom rules update (i + xs.length) t v ys := by
  induction xs generalizing i s value with
  | nil => rfl
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [monitorFoldFrom,step]; rfl
    | some c =>
      simp [monitorFoldFrom,step]
      split
      · rw [ih,show i+1+rest.length = i+(rest.length+1) by omega]
      · rfl

/-- The failure index splits the input into a checked prefix, the offending
action and the unprocessed suffix. The summary excludes the offending step. -/
theorem monitorFoldFrom_error {V : Type} {rules : List (Contract S A E)}
    {update : V → E → V} {i : Nat} {s : S} {value summary : V}
    {path : List A} {f : Failure S A E}
    (hit : m.monitorFoldFrom rules update i s value path = .error (f,summary)) :
    ∃ prior rest signals, path = prior ++ f.action :: rest ∧ f.index = i + prior.length ∧
      m.monitorFrom rules i s prior = .ok ⟨f.before,signals⟩ ∧
      summary = signals.foldl update value ∧ m.step f.before f.action = f.outcome ∧
      match f.outcome with
      | none => f.violations = []
      | some c => f.violations ≠ [] ∧
          f.violations = (rules.filter fun r => !r.test f.before f.action c).map Contract.label := by
  induction path generalizing i s value with
  | nil => contradiction
  | cons a rest ih =>
    cases step : m.step s a with
    | none =>
      simp [monitorFoldFrom,step] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨[],rest,[],rfl,rfl,rfl,rfl,step,rfl⟩
    | some c =>
      simp [monitorFoldFrom,step] at hit
      split at hit
      · rename_i pass
        obtain ⟨prior,tail,events,rfl,index,run,total,move,reason⟩ := ih hit
        refine ⟨a::prior,tail,c.signals ++ events,rfl,by simp; omega,?_,?_,move,reason⟩
        · simp [monitorFrom,step,run]
          rw [ite_eq_left pass]
          rfl
        · rw [List.foldl_append,total]
      · rename_i failed
        simp at hit
        obtain ⟨rfl,rfl⟩ := hit
        refine ⟨[],rest,[],rfl,rfl,rfl,rfl,step,?_,rfl⟩
        simpa using failed

private def collectChecked (rules : List (Contract S A E)) (i : Nat) (s : S) (path : List A) :=
  ((m.monitorFoldFrom rules (fun rev e => e :: rev) i s [] path).mapError Prod.fst).map
    fun (t,rev) => Change.mk t rev.reverse

@[csimp] private theorem monitorFrom_fast : @monitorFrom = @collectChecked := by
  funext S A E game rules i s path
  rw [collectChecked,monitorFoldFrom_eq]
  cases game.monitorFrom rules i s path <;> simp [Except.map]

/-- Check a replay from the initial state with one-based action indices. -/
def monitor (rules : List (Contract S A E)) := m.monitorFrom rules 1 m.initial

theorem monitored_run (rules : List (Contract S A E)) {i : Nat} {s : S}
    {actions : List A} {out : Change S E}
    (h : m.monitorFrom rules i s actions = .ok out) :
    m.runFrom s actions = some out := by
  induction actions generalizing i s out with
  | nil => simp [monitorFrom] at h; subst out; rfl
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [monitorFrom,step,throw] at h
    | some c =>
      simp [monitorFrom,step] at h
      split at h
      · cases tail : m.monitorFrom rules (i+1) c.state rest with
        | error f => rw [tail] at h; contradiction
        | ok v =>
          rw [tail] at h
          change Except.ok _ = Except.ok out at h
          have h := Except.ok.inj h
          subst out
          simp [runFrom,step,ih tail]
      · contradiction

/-- When all contracts hold, monitoring preserves every successful replay. -/
theorem monitor_complete (rules : List (Contract S A E))
    (valid : ∀ r ∈ rules, r.requirement.holds m) {i : Nat} {s : S}
    {actions : List A} {out : Change S E} (h : m.runFrom s actions = some out) :
    m.monitorFrom rules i s actions = .ok out := by
  induction actions generalizing i s out with
  | nil => simp [runFrom] at h; subst out; rfl
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [runFrom, step] at h
    | some c =>
      have pass : ∀ r ∈ rules, r.test s a c = true := fun r hr => valid r hr s a c step
      cases tail : m.runFrom c.state rest with
      | none => simp [runFrom,step,tail] at h
      | some v =>
        simp [runFrom,step,tail] at h
        subst out
        simp [monitorFrom,step,ih (i := i+1) tail]
        rw [ite_eq_left pass]
        rfl

end System
end Gamelib
