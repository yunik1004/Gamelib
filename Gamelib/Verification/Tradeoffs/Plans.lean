import Gamelib.Core.BudgetIndex

/-! Compare supplied plans and index them by resource budget. -/

namespace Gamelib

structure Tradeoff (A : Type) where
  price : Nat
  usage : Nat
  path : List A
  deriving Repr, DecidableEq

inductive Tradeoffs (A : Type) where
  | complete (plans : List (Tradeoff A))
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

namespace Tradeoff
variable {A : Type}

def covers (x : Tradeoff A) (price usage : Nat) := x.price ≤ price && x.usage ≤ usage

def dominates (x y : Tradeoff A) := x.covers y.price y.usage

/-- Reuse one frontier for several inclusive usage budgets. -/
def bestWithin (plans : List (Tradeoff A)) (budget : Nat) :=
  (plans.filter fun p => p.usage ≤ budget).minOn? Tradeoff.price

/-- Build once when many budgets share the same plans. -/
def index (plans : List (Tradeoff A)) : BudgetIndex (Tradeoff A) :=
  BudgetIndex.build price usage plans

@[simp] theorem lookup_index (plans : List (Tradeoff A)) (budget : Nat) :
    (index plans).lookup budget = bestWithin plans budget :=
  BudgetIndex.lookup_build price usage plans budget

end Tradeoff

end Gamelib
