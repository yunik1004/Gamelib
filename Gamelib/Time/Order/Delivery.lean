import Gamelib.Time.Order

/-! Split chronological records into consecutive batches at observation ticks. -/

namespace Gamelib.TimeOrder
variable {A : Type} (tick : A → Nat) (xs : List A)

/-- Deliver events after the previous observation through the current one. -/
def between (previous current : Nat) :=
  xs.filter fun x => previous < tick x && tick x ≤ current

theorem between_append (ordered : xs.Pairwise fun a b => tick a ≤ tick b)
    (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    between tick xs a c = between tick xs a b ++ between tick xs b c := by
  have split := TimeOrder.split_through tick (between tick xs a c) b (ordered.filter _)
  rw [split]
  unfold between
  rw [List.filter_filter,List.filter_filter]
  congr 1 <;> apply List.filter_congr <;> intros <;> apply Bool.eq_iff_iff.mpr <;>
    simp <;> omega

/-- Consume the due prefix of a chronological queue and retain the future tail. -/
def drain (through : Nat) : List A × List A :=
  let due := fun x : A => decide (tick x ≤ through)
  (xs.takeWhile due,xs.dropWhile due)

/-- Rejoining the due prefix and the remaining queue recovers the input,
even when timestamps are out of order. -/
theorem drain_append (through : Nat) :
    (drain tick xs through).1 ++ (drain tick xs through).2 = xs :=
  List.takeWhile_append_dropWhile

theorem drain_spec (ordered : xs.Pairwise fun a b => tick a ≤ tick b) (through : Nat) :
    drain tick xs through =
      (xs.filter (fun x => tick x ≤ through),xs.filter (fun x => through < tick x)) := by
  exact Prod.ext (TimeOrder.takeWhile_eq_filter tick xs through ordered)
    (TimeOrder.dropWhile_eq_filter tick xs through ordered)

private def drainFast (through : Nat) := xs.span fun x => tick x ≤ through

private theorem span_loop (due : A → Bool) (acc : List A) :
    List.span.loop due xs acc = (acc.reverse ++ xs.takeWhile due,xs.dropWhile due) := by
  induction xs generalizing acc with
  | nil => simp [List.span.loop]
  | cons x xs ih =>
    cases h : due x <;> simp [List.span.loop,h,ih]

@[csimp] private theorem drain_fast : @drain = @drainFast := by
  funext A tick xs through
  simp [drainFast,List.span,span_loop,drain]

theorem drain_next (ordered : xs.Pairwise fun a b => tick a ≤ tick b)
    (a b : Nat) (le : a ≤ b) :
    drain tick (drain tick xs a).2 b = (between tick xs a b,(drain tick xs b).2) := by
  rw [drain_spec tick xs ordered a,drain_spec tick xs ordered b]
  dsimp only
  rw [drain_spec tick _ (ordered.filter _) b,List.filter_filter,List.filter_filter]
  unfold between
  congr 1 <;> apply List.filter_congr <;> intros <;> apply Bool.eq_iff_iff.mpr <;>
    simp <;> omega

/-- After draining through a tick, a request at that tick or earlier consumes nothing. -/
theorem drain_idle (a b : Nat) (le : b ≤ a) :
    drain tick (drain tick xs a).2 b = ([],(drain tick xs a).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : tick x ≤ a
    · simpa [drain,h] using ih
    simp [drain,h,show ¬tick x ≤ b by omega]

/-- Two successive drains consume exactly the prefix through the larger tick.
This also holds for queues in which a future record blocks earlier timestamps. -/
theorem drain_max (a b : Nat) :
    drain tick xs (max a b) =
      ((drain tick xs a).1 ++ (drain tick (drain tick xs a).2 b).1,
        (drain tick (drain tick xs a).2 b).2) := by
  by_cases le : b ≤ a
  · simp [Nat.max_eq_left le,drain_idle tick xs a b le]
  rw [Nat.max_eq_right (by omega)]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : tick x ≤ a
    · have hb : tick x ≤ b := by omega
      have due := congrArg Prod.fst ih
      have rest := congrArg Prod.snd ih
      exact Prod.ext (by simpa [drain,h,hb] using congrArg (List.cons x) due)
        (by simpa [drain,h,hb] using rest)
    simp [drain,h]

/-- The last delivered record, if any, and the pending records in time order. -/
structure Cursor (A : Type) where
  latest? : Option A
  remaining : List A
  deriving Repr, DecidableEq

/-- Start before tick zero. Sort once and leave every record pending. -/
def Cursor.start (tick : A → Nat) (records : List A) : Cursor A :=
  ⟨none,sort tick records⟩

/-- Consume the remaining records through the given tick. An earlier tick
leaves the cursor in place. Use a new cursor to rewind. -/
def Cursor.advance (cur : Cursor A) (tick : A → Nat) (through : Nat) : List A × Cursor A :=
  let (due,rest) := drain tick cur.remaining through
  (due,⟨due.getLast?.or cur.latest?,rest⟩)

/-- A repeated or earlier request keeps the cursor and returns no records. -/
theorem Cursor.advance_idle (cur : Cursor A) (tick : A → Nat) (a b : Nat) (le : b ≤ a) :
    (cur.advance tick a).2.advance tick b = ([],(cur.advance tick a).2) := by
  simp [advance,drain_idle tick cur.remaining a b le]

/-- Returning both batches in order gives the same records and final cursor
as advancing directly to the later of the two requested ticks. -/
theorem Cursor.advance_append (cur : Cursor A) (tick : A → Nat) (a b : Nat) :
    cur.advance tick (max a b) =
      ((cur.advance tick a).1 ++ ((cur.advance tick a).2.advance tick b).1,
        ((cur.advance tick a).2.advance tick b).2) := by
  simp only [advance,drain_max tick cur.remaining a b,List.getLast?_append]
  cases (drain tick (drain tick cur.remaining a).2 b).1.getLast? <;> rfl

end Gamelib.TimeOrder
