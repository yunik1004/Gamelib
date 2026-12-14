import Gamelib.Core.Foundation
namespace Gamelib

/-- Count units by resource kind. The design chooses when to supply and consume them. -/
abbrev Stock (Kind : Type) := Kind → Nat

def sufficient {K : Type} (stock cost : Stock K) : Prop :=
  ∀ k, cost k ≤ stock k

def consume {K : Type} (stock cost : Stock K) (_ : sufficient stock cost) : Stock K :=
  fun k => stock k - cost k

theorem consume_balance {K : Type} (s c : Stock K) (h : sufficient s c) (k : K) :
    consume s c h k + c k = s k := Nat.sub_add_cancel (h k)

/-- Finite integer weights are independent of the random source. -/
structure Distribution (Outcome : Type) where
  entries : List (Outcome × Nat)
  positive : 0 < (entries.map Prod.snd).sum

namespace Distribution
variable {O : Type}

def select (xs : List (O × Nat)) (ticket : Fin (xs.map Prod.snd).sum) : O :=
  match xs with
  | [] => Fin.elim0 ticket
  | (outcome,w) :: rest =>
    if h : ticket.val < w then outcome
    else select rest ⟨ticket.val - w, by
      have bound := ticket.isLt
      simp at bound
      omega⟩

def draw (d : Distribution O) (ticket : Fin (d.entries.map Prod.snd).sum) : O :=
  select d.entries ticket
end Distribution
end Gamelib
