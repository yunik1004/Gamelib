import Gamelib.Core.Probability.Evolution
import Gamelib.Core.Probability.Compact
import Gamelib.Core.Grouping.Distinct
import Std.Data.HashMap

/-! Merge hashable outcomes in first occurrence order, once or after each transition. -/

namespace Gamelib.Distribution
variable {A : Type} [DecidableEq A] [Hashable A]

private def weights (rows : List (A × Nat)) : Std.HashMap A Nat :=
  rows.foldl (fun m x => m.insert x.1 (m.getD x.1 0 + x.2)) ∅

private theorem lookup (rows : List (A × Nat)) (k : A) :
    (weights rows).getD k 0 = countTickets rows (· == k) := by
  suffices ∀ m : Std.HashMap A Nat,
      (rows.foldl (fun m x => m.insert x.1 (m.getD x.1 0 + x.2)) m).getD k 0 =
        m.getD k 0 + countTickets rows (· == k) by simpa [weights] using this ∅
  induction rows with
  | nil => simp [countTickets]
  | cons x xs ih =>
    intro m
    rw [List.foldl_cons, ih]
    by_cases h : x.1 = k <;>
      simp [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert, h,
        countTickets, Nat.add_assoc]

private def indexedRows (rows : List (A × Nat)) :=
  let m := weights rows
  Internal.normalize ((distinctFirstBy Prod.fst rows).map fun row => (row.1, m.getD row.1 0))

private theorem indexedRows_eq (rows : List (A × Nat)) :
    indexedRows rows = Internal.normalize ((rows.map Prod.fst).eraseDups.map fun k =>
      (k, countTickets rows (· == k))) := by
  rw [← distinctFirstBy_keys]
  simp only [indexedRows, List.map_map, Function.comp_def, lookup]

/-- Start in a list and switch to a hash table when more than `limit` distinct
keys precede an unread row. Carry the accumulated weights into the hash table. -/
def Internal.compactAdaptive (d : Distribution A) (limit : Nat) :=
  compactResume d limit indexedRows

theorem Internal.compactAdaptive_eq (d : Distribution A) (limit : Nat) :
    compactAdaptive d limit = d.compact.entries :=
  compactResume_eq d limit indexedRows indexedRows_eq

/-- Merge weights by key and reduce by their greatest common divisor.
An initial zero-weight row fixes its outcome's position if a later row adds weight. -/
def compactIndexed (d : Distribution A) : Distribution A :=
  ⟨indexedRows d.entries, by rw [indexedRows_eq, ← Internal.compact_entries]; exact d.compact.positive⟩

@[simp] theorem compactIndexed_eq (d : Distribution A) : d.compactIndexed = d.compact := by
  simp [compactIndexed, indexedRows_eq, ← Internal.compact_entries]

/-- Use a bounded list scan to avoid allocating a hash table for small inputs. -/
def Internal.compactAuto (d : Distribution A) :=
  if d.entries[64]?.isSome then d.compactIndexed else d.compact

theorem Internal.compactAuto_eq (d : Distribution A) : Internal.compactAuto d = d.compact := by
  simp [Internal.compactAuto]

/-- Merge equal outcomes with a hash table after each transition. At zero ticks
keep the initial rows unchanged. Repeated ordered rows permit skipping whole periods. -/
def evolveIndexed (d : Distribution A) (step : A → Distribution A) (ticks : Nat) :=
  Internal.evolveWith compactIndexed compactIndexed_eq d step ticks

/-- Both runs agree on row order and exact weights, even with hash collisions. -/
@[simp] theorem evolveIndexed_eq (d : Distribution A) (step : A → Distribution A) (ticks : Nat) :
    d.evolveIndexed step ticks = d.evolve step ticks :=
  Internal.evolveWith_eq _ _ _ _ _

end Gamelib.Distribution
