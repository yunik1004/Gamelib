/-! Accumulate exact totals without building a list of intermediate values. -/

namespace Gamelib

variable {A B : Type} [Zero B] [Add B]

/-- Sum one contribution per entry, including duplicates. The empty total is zero.
Compiled code adds the values from left to right in one pass. -/
def sumBy [Std.Associative (α := B) (· + ·)]
    [Std.LawfulIdentity (α := B) (· + ·) 0]
    (value : A → B) (xs : List A) : B := (xs.map value).sum

@[simp] theorem sumBy_eq [Std.Associative (α := B) (· + ·)]
    [Std.LawfulIdentity (α := B) (· + ·) 0]
    (value : A → B) (xs : List A) :
    sumBy value xs = (xs.map value).sum := rfl

@[inline] private def sumByTR [Std.Associative (α := B) (· + ·)]
    [Std.LawfulIdentity (α := B) (· + ·) 0]
    (value : A → B) (xs : List A) :=
  xs.foldl (fun total x => total + value x) 0

@[csimp] private theorem sumBy_fast : @sumBy = @sumByTR := by
  funext A B zero add assoc unit value xs
  rw [sumBy,List.sum_eq_foldl,List.foldl_map]
  rfl

end Gamelib
