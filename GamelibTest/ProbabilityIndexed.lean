import Gamelib.Core.Probability.RatesIndexed

namespace GamelibTest.ProbabilityIndexed
open Gamelib

private structure Key where
  id : Nat
  deriving DecidableEq

private instance : Hashable Key where
  hash _ := 0

-- The zero-weight first occurrence fixes the position of key 2. Key 3 never gains weight.
private def repeated : Distribution Key :=
  ⟨[(⟨2⟩,0), (⟨3⟩,0), (⟨1⟩,6), (⟨2⟩,0), (⟨0⟩,12), (⟨2⟩,9), (⟨1⟩,9)], by decide⟩

#guard repeated.compactIndexed.entries == [(⟨2⟩,3), (⟨1⟩,5), (⟨0⟩,4)]
#guard repeated.ratesIndexed == [(⟨2⟩,1/4), (⟨1⟩,5/12), (⟨0⟩,1/3)]

-- Every four-row table on three colliding keys with weights 0, 1 or 2.
private def compare (code : Nat) : Bool :=
  let rows := (List.range 4).map fun i =>
    let digit := code / 9^i % 9
    (Key.mk (digit / 3), digit % 3)
  match Distribution.ofEntries? rows with
  | none => rows.all (·.2 == 0)
  | some d => d.compactIndexed.entries == d.compact.entries && d.ratesIndexed == d.rates

#guard (List.range (9^4)).all compare

-- Descending keys expose iteration order changes. The common divisor is exactly six.
private def distinct (n : Nat) : Bool :=
  let keys := (List.range n).reverse
  let rows := keys.map fun i => (i, 6 * (i + 1))
  (Distribution.ofEntries? rows).any fun d =>
    let total : Rat := ↑(n * (n + 1) / 2)
    d.compactIndexed.entries == keys.map (fun i => (i, i + 1)) &&
      d.ratesIndexed == keys.map (fun i => (i, (i.succ : Rat) / total))

#guard distinct 100000

private def blend (k : Key) : Distribution Key :=
  ⟨[(⟨(k.id+1)%3⟩,0), (k,2), (⟨0⟩,1), (⟨1⟩,2), (⟨2⟩,3)], by simp⟩

-- The raw rows survive tick zero. On the first transition, the leading
-- zero-weight branch determines which of the three colliding keys comes first.
#guard (repeated.evolveIndexed blend 0).entries == repeated.entries
#guard (repeated.evolveIndexed blend 1).entries == [(⟨0⟩,10), (⟨2⟩,21), (⟨1⟩,17)]
#guard (List.range 12).all fun n =>
  (repeated.evolveIndexed blend n).entries == (repeated.evolve blend n).entries

private def rotateKey (k : Key) : Distribution Key := .certain ⟨(k.id+1)%3⟩

-- The first tick merges keys 3 and 0. Two ticks remain after the complete periods.
#guard (repeated.evolveIndexed rotateKey (3*10^30+2)).entries ==
  [(⟨1⟩,3), (⟨2⟩,4), (⟨0⟩,5)]

end GamelibTest.ProbabilityIndexed
