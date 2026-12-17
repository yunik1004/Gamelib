/-! Pointwise stock requirements and spending by resource kind. -/

namespace Gamelib

/-- Count units by resource kind. The design chooses when to supply and consume them. -/
abbrev Stock (Kind : Type) := Kind → Nat

def sufficient {K : Type} (stock cost : Stock K) : Prop :=
  ∀ k, cost k ≤ stock k

def consume {K : Type} (stock cost : Stock K) (_ : sufficient stock cost) : Stock K :=
  fun k => stock k - cost k

theorem consume_balance {K : Type} (s c : Stock K) (h : sufficient s c) (k : K) :
    consume s c h k + c k = s k := Nat.sub_add_cancel (h k)

end Gamelib
