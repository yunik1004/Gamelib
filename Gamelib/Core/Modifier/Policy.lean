import Gamelib.Core.Modifier.Choices

/-! Replay state transitions, check budget limits and enumerate permitted paths. -/

namespace Gamelib.Modifier
variable {Id : Type}

/-- A choice may change the state available to later stages or reject the path.
The final predicate can require, for example, that a budget is spent exactly. -/
structure Policy (S Id : Type) where
  initial : S
  next : S → Choice Id → Option S
  accept : S → Bool := fun _ => true

namespace Policy
variable {S : Type} (p : Policy S Id)

/-- Replay the choices to recover the final state before checking acceptance. -/
def finish? (r : Result Id) : Option S :=
  (r.trace.map Prod.fst).foldlM p.next p.initial

def permits (r : Result Id) := (p.finish? r).any p.accept

/-- Exhaustive reference for small tables. Rejected prefixes and final states are excluded. -/
def outcomes (base : Rat) (stages : List (Stage Id)) :=
  (Modifier.outcomes base stages).filter p.permits

/-- Spend a shared budget across stages. Unspent units are allowed. -/
def budget (cap : Nat) (cost : Choice Id → Nat) : Policy Nat Id where
  initial := cap
  next left c := if cost c ≤ left then some (left - cost c) else none

private theorem spend (cost : Choice Id → Nat) (cs : List (Choice Id)) (n : Nat) :
    cs.foldlM (budget n cost).next n =
      if (cs.map cost).sum ≤ n then some (n - (cs.map cost).sum) else none := by
  induction cs generalizing n with
  | nil => simp [budget]
  | cons c cs ih =>
    rw [List.foldlM_cons,List.map_cons,List.sum_cons]
    by_cases h : cost c ≤ n
    · simp only [budget,h,↓reduceIte,Option.bind_eq_bind,Option.bind_some] at ih ⊢
      rw [ih]
      split <;> split <;> first | rfl | congr 1 <;> omega
    simp [budget,h,show ¬cost c + (cs.map cost).sum ≤ n by omega]

theorem budget_permits (cap : Nat) (cost : Choice Id → Nat) (r : Result Id) :
    (budget cap cost).permits r ↔ (r.trace.map fun x => cost x.1).sum ≤ cap := by
  unfold permits finish?
  rw [show (budget cap cost).initial = cap from rfl,spend,List.map_map]
  simp only [Function.comp_def]
  split <;> simp_all [budget]

end Policy

end Gamelib.Modifier
