/-! Look up events by index or tick. Several events may share a tick. -/

namespace Gamelib

/-- An unbounded sequence of event ticks with a lower bound search.
`firstIndex t` skips exactly the events strictly before `t`. -/
structure EventGrid where
  due : Nat → Nat
  firstIndex : Nat → Nat
  firstIndex_le_iff : ∀ t i, firstIndex t ≤ i ↔ t ≤ due i

namespace EventGrid
variable (grid : EventGrid)

theorem due_mono {i j : Nat} (h : i ≤ j) : grid.due i ≤ grid.due j :=
  (grid.firstIndex_le_iff _ _).mp
    (Nat.le_trans ((grid.firstIndex_le_iff _ _).mpr (Nat.le_refl _)) h)

/-- First event tick at or after the request. -/
def nextTick (t : Nat) : Nat := grid.due (grid.firstIndex t)

theorem nextTick_spec (t : Nat) :
    t ≤ grid.nextTick t ∧ ∀ i, t ≤ grid.due i → grid.nextTick t ≤ grid.due i :=
  ⟨(grid.firstIndex_le_iff t _).mp (Nat.le_refl _),
    fun i h => grid.due_mono ((grid.firstIndex_le_iff t i).mpr h)⟩

theorem firstIndex_mono {a b : Nat} (h : a ≤ b) : grid.firstIndex a ≤ grid.firstIndex b :=
  (grid.firstIndex_le_iff a _).mpr (Nat.le_trans h (grid.nextTick_spec b).1)

/-- Ticks until the next event, including a zero wait for a current event. -/
def waitTicks (t : Nat) : Nat := grid.nextTick t - t

theorem add_waitTicks (t : Nat) : t + grid.waitTicks t = grid.nextTick t :=
  Nat.add_sub_of_le (grid.nextTick_spec t).1

theorem waitTicks_le_iff (t limit : Nat) :
    grid.waitTicks t ≤ limit ↔ ∃ i, t ≤ grid.due i ∧ grid.due i ≤ t + limit := by
  have eq := grid.add_waitTicks t
  constructor
  · intro h
    exact ⟨grid.firstIndex t, (grid.nextTick_spec t).1, show grid.nextTick t ≤ t + limit by omega⟩
  · rintro ⟨i,start,stop⟩
    have := (grid.nextTick_spec t).2 i start
    omega

theorem waitTicks_eq_zero_iff (t : Nat) :
    grid.waitTicks t = 0 ↔ ∃ i, grid.due i = t := by
  rw [← Nat.le_zero_eq, waitTicks_le_iff, Nat.add_zero]
  exact exists_congr fun _ => ⟨fun h => Nat.le_antisymm h.2 h.1, fun h => by omega⟩

/-- Event indices in `[start, stop)`. Empty or reversed ranges give an empty list. -/
def indices (start stop : Nat) :=
  List.range' (grid.firstIndex start) (grid.firstIndex stop - grid.firstIndex start)

theorem mem_indices (start stop i : Nat) :
    i ∈ grid.indices start stop ↔ start ≤ grid.due i ∧ grid.due i < stop := by
  rw [indices,List.mem_range',← grid.firstIndex_le_iff,← Nat.not_le,← grid.firstIndex_le_iff]
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · intro h
    exact ⟨i - grid.firstIndex start,by omega,by omega⟩

private theorem append_ranges {x y z : Nat} (xy : x ≤ y) (yz : y ≤ z) :
    List.range' x (y-x) ++ List.range' y (z-y) = List.range' x (z-x) := by
  rw [show z-x = y-x + (z-y) by omega, ← List.range'_append_1, Nat.add_sub_of_le xy]

/-- An event on the split tick belongs to the second range. -/
theorem indices_append {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    grid.indices a b ++ grid.indices b c = grid.indices a c := by
  exact append_ranges (grid.firstIndex_mono ab) (grid.firstIndex_mono bc)

/-- Apply a playback schedule to the source ticks of this grid.
The result keeps source indices, even when several ticks coincide. -/
def through (playback : EventGrid) : EventGrid where
  due i := playback.due (grid.due i)
  firstIndex t := grid.firstIndex (playback.firstIndex t)
  firstIndex_le_iff t i :=
    (grid.firstIndex_le_iff _ i).trans (playback.firstIndex_le_iff t _)

theorem through_assoc (middle playback : EventGrid) :
    (grid.through middle).through playback = grid.through (middle.through playback) := rfl

theorem indices_through (playback : EventGrid) (start stop : Nat) :
    (grid.through playback).indices start stop =
      grid.indices (playback.firstIndex start) (playback.firstIndex stop) := rfl

/-- First pending index among the first `size` events, including events due at `t`. -/
def nextIndex? (size t : Nat) : Option Nat :=
  let i := grid.firstIndex t
  if i < size then some i else none

theorem nextIndex_eq_some_iff (size t i : Nat) :
    grid.nextIndex? size t = some i ↔
      i < size ∧ t ≤ grid.due i ∧ ∀ j, t ≤ grid.due j → i ≤ j := by
  simp only [nextIndex?, ← grid.firstIndex_le_iff]
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ ⟨h, Nat.le_refl _, fun _ le => le⟩,
      fun ok => Nat.le_antisymm ok.2.1 (ok.2.2 _ (Nat.le_refl _))⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    omega

theorem nextIndex_eq_none_iff (size t : Nat) :
    grid.nextIndex? size t = none ↔ ∀ i < size, grid.due i < t := by
  simp only [nextIndex?, ← Nat.not_le (a := t), ← grid.firstIndex_le_iff]
  split
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun all => all _ h (Nat.le_refl _)
  · rename_i h
    exact iff_of_true rfl fun _ lt le => h (Nat.lt_of_le_of_lt le lt)

/-- Indices in `[start, stop)` for a clip with `size` events.
Clamp both bounds before allocating the list. -/
def clipIndices (size start stop : Nat) : List Nat :=
  let a := min size (grid.firstIndex start)
  List.range' a (min size (grid.firstIndex stop) - a)

theorem mem_clipIndices (size start stop i : Nat) :
    i ∈ grid.clipIndices size start stop ↔
      i < size ∧ start ≤ grid.due i ∧ grid.due i < stop := by
  simp only [clipIndices, List.mem_range', Nat.one_mul]
  have := grid.firstIndex_le_iff start i
  have := grid.firstIndex_le_iff stop i
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · intro h
    exact ⟨i - min size (grid.firstIndex start),by omega,by omega⟩

theorem clipIndices_append (size : Nat) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    grid.clipIndices size a b ++ grid.clipIndices size b c = grid.clipIndices size a c :=
  append_ranges (x := min size (grid.firstIndex a)) (y := min size (grid.firstIndex b))
    (z := min size (grid.firstIndex c)) (by have := grid.firstIndex_mono ab; omega)
    (by have := grid.firstIndex_mono bc; omega)

theorem clipIndices_through (playback : EventGrid) (size start stop : Nat) :
    (grid.through playback).clipIndices size start stop =
      grid.clipIndices size (playback.firstIndex start) (playback.firstIndex stop) := rfl

end EventGrid
end Gamelib
