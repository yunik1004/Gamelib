import Gamelib.Logic.Specification
namespace Gamelib

/-- Check an action against its initial state, final state and emitted events. -/
structure Contract (State Action Event : Type) where
  label : String
  test : State → Action → Change State Event → Bool

namespace Contract
variable {S A E : Type}

def requirement (c : Contract S A E) : Requirement (System S A E) :=
  ⟨c.label,fun m => ∀ s a out, m.step s a = some out → c.test s a out = true⟩

def whenAction (c : Contract S A E) (guard : S → A → Bool) : Contract S A E :=
  ⟨c.label,fun s a out => !guard s a || c.test s a out⟩

def compareBy {V : Type} (name : String) (read : S → V) (rel : V → V → Bool) :
    Contract S A E :=
  ⟨name,fun s _ out => rel (read s) (read out.state)⟩

def nondecreasing (name : String) (read : S → Nat) : Contract S A E :=
  compareBy name read (· ≤ ·)

def increasesByAtMost (name : String) (read : S → Nat) (bound : Nat) : Contract S A E :=
  compareBy name read (fun old new => new ≤ old + bound)

def emits (name : String) (accept : E → Bool) (count : Nat) : Contract S A E :=
  ⟨name,fun _ _ out => (out.signals.filter accept).length == count⟩

def preserves {V : Type} [DecidableEq V] (name : String) (read : S → V) : Contract S A E :=
  compareBy name read (fun x y => decide (x = y))

end Contract

structure Failure (S A E : Type) where
  index : Nat
  before : S
  action : A
  outcome : Option (Change S E)
  violations : List String
  deriving Repr

namespace System
variable {S A E : Type} (m : System S A E)

def monitorFrom (rules : List (Contract S A E)) (index : Nat) (s : S) :
    List A → Except (Failure S A E) (Change S E)
  | [] => .ok ⟨s,[]⟩
  | a :: rest => do
    let some out := m.step s a | throw ⟨index,s,a,none,[]⟩
    let errors := (rules.filter fun r => !r.test s a out).map Contract.label
    unless errors.isEmpty do throw ⟨index,s,a,some out,errors⟩
    let tail ← monitorFrom rules (index+1) out.state rest
    return ⟨tail.state,out.signals ++ tail.signals⟩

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
