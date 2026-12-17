/-! Properties, logical requirements and executable checks. -/

namespace Gamelib

variable {A : Type}

structure Property (Subject Value : Type) where
  name : String
  read : Subject → Value

structure Requirement (Subject : Type) where
  label : String
  holds : Subject → Prop

def Requirement.both (a b : Requirement A) : Requirement A :=
  ⟨a.label ++ " ∧ " ++ b.label, fun x => a.holds x ∧ b.holds x⟩

def Requirement.when (condition : A → Prop) (r : Requirement A) : Requirement A :=
  ⟨r.label, fun x => condition x → r.holds x⟩

def Property.satisfies {V : Type} (p : Property A V) (test : V → Prop) : Requirement A :=
  ⟨p.name, fun x => test (p.read x)⟩

structure Check (Subject : Type) where
  message : String
  test : Subject → Bool

def Requirement.toCheck (r : Requirement A) [DecidablePred r.holds] : Check A :=
  ⟨r.label, fun x => decide (r.holds x)⟩

theorem Requirement.check_iff (r : Requirement A) [DecidablePred r.holds] (x : A) :
    r.toCheck.test x = true ↔ r.holds x := by simp [toCheck]

namespace Check
variable {S T : Type}

/-- Lift a check on one subsystem to a shared model. -/
def on (rule : Check S) (read : T → S) : Check T :=
  ⟨rule.message, fun x => rule.test (read x)⟩

def when (rule : Check S) (guard : S → Bool) : Check S :=
  ⟨rule.message, fun x => !guard x || rule.test x⟩

/-- Stop at the first failed check without collecting diagnostic messages. -/
def passes (rules : List (Check S)) (s : S) : Bool :=
  rules.all fun r => r.test s

theorem passes_iff (rules : List (Check S)) (s : S) :
    passes rules s ↔ ∀ r ∈ rules, r.test s = true :=
  List.all_eq_true

/-- Report the first failure in declaration order. -/
def firstFailure? (rules : List (Check S)) (s : S) : Option String :=
  (rules.find? fun r => !r.test s).map Check.message

def failures (rules : List (Check S)) (s : S) :=
  (rules.filter fun r => !r.test s).map Check.message

theorem failures_iff (rules : List (Check S)) (s : S) :
    failures rules s = [] ↔ ∀ r ∈ rules, r.test s = true := by
  simp [failures, List.filter_eq_nil_iff]

theorem firstFailure_eq_head (rules : List (Check S)) (s : S) :
    firstFailure? rules s = (failures rules s).head? := by
  simp [firstFailure?,failures,List.head?_filter]

theorem passes_eq_isEmpty (rules : List (Check S)) (s : S) :
    passes rules s = (failures rules s).isEmpty := by
  rw [Bool.eq_iff_iff,passes_iff,List.isEmpty_iff,failures_iff]

theorem firstFailure_eq_none_iff (rules : List (Check S)) (s : S) :
    firstFailure? rules s = none ↔ passes rules s := by
  simp [firstFailure_eq_head,passes_eq_isEmpty]

def toRequirement (rule : Check S) : Requirement S := ⟨rule.message,fun s => rule.test s⟩

end Check

end Gamelib
