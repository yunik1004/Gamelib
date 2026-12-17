import Gamelib.Core.Probability.Indexed
import Gamelib.Core.Probability.Rates

/-! Compute exact outcome probabilities using a hash table to merge repeated rows. -/

namespace Gamelib.Distribution

variable {A : Type}

/-- Convert compacted ticket counts to exact shares of their total. -/
def Internal.ratesOfEntries (entries : List (A × Nat)) : List (A × Rat) :=
  let total := (totalWeight entries : Rat)
  entries.map fun (a,n) => (a,(n : Rat) / total)

variable [DecidableEq A] [Hashable A]

/-- List positive probabilities in first occurrence order. A zero-weight row
reserves its outcome's position if a later row contributes positive weight. -/
def ratesIndexed (d : Distribution A) : List (A × Rat) :=
  Internal.ratesOfEntries d.compactIndexed.entries

@[simp] theorem ratesIndexed_eq (d : Distribution A) : d.ratesIndexed = d.rates := by
  unfold ratesIndexed
  rw [compactIndexed_eq]
  rfl

end Gamelib.Distribution
