import Gamelib.Verification.CostRoute.Budget
import Gamelib.Verification.CostRoute.Certificate
import Gamelib.Verification.CostRoute.Replay
import Gamelib.Verification.CostRoute.Result
import Gamelib.Verification.CostRoute.Search

/-! Search for the cheapest route with or without a resource cap. -/

namespace Gamelib.System
variable {S A E : Type} (m : System S A E)
    (cost spend : S → A → Change S E → Nat) (budget : Nat)

variable (actions : List A) (choices : S → List A) (goal : S → Bool)

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- Minimize cost with state-dependent choices and an inclusive resource cap. -/
def cheapestWithinBy (limit : Nat) :=
  (m.capped spend budget).cheapestBy (liftCost cost) (fun x => choices x.1) (fun x => goal x.1) limit

theorem cheapestWithinBy_sound (limit : Nat) :
    CostRoute.Spec (m.WithinBy cost spend budget choices goal)
      (m.cheapestWithinBy cost spend budget choices goal limit) :=
  CostRoute.Spec.transfer ((m.capped spend budget).cheapestBy_sound (liftCost cost)
    (fun x => choices x.1) (fun x => goal x.1) limit)
    (fun path n => (m.withinBy_iff cost spend budget choices goal path n).symm)

/-- Minimize one cost while imposing an inclusive upper bound on another. -/
def cheapestWithin (limit : Nat) :=
  m.cheapestWithinBy cost spend budget (fun _ => actions) goal limit

theorem cheapestWithin_sound (limit : Nat) :
    match m.cheapestWithin cost spend budget actions goal limit with
    | .found d path => m.Within cost spend budget actions goal path d ∧
        ∀ other n, m.Within cost spend budget actions goal other n → d ≤ n
    | .unreachable => ∀ path n, ¬m.Within cost spend budget actions goal path n
    | .cutoff lower => ∀ path n, m.Within cost spend budget actions goal path n → lower ≤ n
    | .invalidCertificate => True := by
  have ok : CostRoute.Spec (m.Within cost spend budget actions goal)
      (m.cheapestWithin cost spend budget actions goal limit) :=
    CostRoute.Spec.transfer (m.cheapestWithinBy_sound cost spend budget (fun _ => actions) goal limit)
      (m.withinBy_fixed cost spend budget actions goal)
  cases h : m.cheapestWithin cost spend budget actions goal limit <;> rw [h] at ok <;> exact ok

end Gamelib.System
