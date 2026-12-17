/-! Interpret route prices and lower bounds without a transition system. -/

namespace Gamelib

inductive CostRoute (A : Type) where
  | found (cost : Nat) (path : List A)
  | unreachable
  | cutoff (lowerBound : Nat)
  | invalidCertificate
  deriving DecidableEq, Repr

/-- Compare against every finite path that satisfies the price predicate. -/
def CostRoute.Spec {A : Type} (valid : List A → Nat → Prop) : CostRoute A → Prop
  | .found d path => valid path d ∧ ∀ other n, valid other n → d ≤ n
  | .unreachable => ∀ path n, ¬valid path n
  | .cutoff lower => ∀ path n, valid path n → lower ≤ n
  | .invalidCertificate => True

theorem CostRoute.Spec.transfer {A : Type} {p q : List A → Nat → Prop} {result : CostRoute A}
    (h : CostRoute.Spec p result) (eq : ∀ path n, p path n ↔ q path n) :
    CostRoute.Spec q result := by
  rwa [← show p = q from funext fun path => funext fun n => propext (eq path n)]

end Gamelib
