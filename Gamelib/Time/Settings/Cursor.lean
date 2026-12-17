import Gamelib.Time.Spacetime.Delivery
import Gamelib.Time.Order

/-! Play setting changes from the beginning without building a search index. -/

namespace Gamelib.Timed
variable {S : Type}

/-- Current value and pending assignments in chronological order. -/
structure Cursor (S : Type) where
  value : S
  remaining : Timeline Nat S
  deriving Repr, DecidableEq

/-- Keep the initial value until the first advance. Tick-zero writes are pending. -/
def Cursor.start (initial : S) (changes : Timeline Nat S) : Cursor S :=
  ⟨initial,TimeOrder.sort atTime changes⟩

/-- Deliver every pending assignment through the tick, including simultaneous
writes. Keep the current value when the batch is empty. -/
def Cursor.advance (cur : Cursor S) (through : Nat) : Timeline Nat S × Cursor S :=
  let (due,rest) := drain cur.remaining through
  (due,⟨(due.getLast?.map Timed.event).getD cur.value,rest⟩)

theorem Cursor.advance_idle (cur : Cursor S) (a b : Nat) (le : b ≤ a) :
    (cur.advance a).2.advance b = ([],(cur.advance a).2) := by
  simp [advance,drain_idle cur.remaining a b le]

/-- Consecutive batches preserve every write and the final setting value. -/
theorem Cursor.advance_append (cur : Cursor S) (a b : Nat) :
    cur.advance (max a b) =
      ((cur.advance a).1 ++ ((cur.advance a).2.advance b).1,((cur.advance a).2.advance b).2) := by
  simp only [advance,drain_max cur.remaining a b,List.getLast?_append]
  cases (drain (drain cur.remaining a).2 b).1.getLast? <;> rfl

/-- Advance without retaining the delivered batch. Use this for repeated value reads. -/
def Cursor.through (cur : Cursor S) (t : Nat) := (cur.advance t).2

theorem Cursor.through_max (cur : Cursor S) (a b : Nat) :
    (cur.through a).through b = cur.through (max a b) :=
  (congrArg Prod.snd (cur.advance_append a b)).symm

private def skipThrough (t : Nat) (v : S) : Timeline Nat S → Cursor S
  | [] => ⟨v,[]⟩
  | x :: xs => if x.atTime ≤ t then skipThrough t x.event xs else ⟨v,x :: xs⟩

private def Cursor.throughFast (cur : Cursor S) (t : Nat) := skipThrough t cur.value cur.remaining

@[csimp] private theorem Cursor.through_fast : @Cursor.through = @Cursor.throughFast := by
  funext S cur t
  obtain ⟨v,xs⟩ := cur
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.atTime ≤ t
    · simp only [throughFast,skipThrough,h,ite_true]
      rw [show skipThrough t x.event xs = _ from (ih x.event).symm]
      simp [through,advance,drain,h,List.getLast?_cons]
    simp [throughFast,skipThrough,through,advance,drain,h]

theorem Cursor.through_of_le (cur : Cursor S) (a b : Nat) (le : a ≤ b) :
    (cur.through a).through b = cur.through b := by
  rw [cur.through_max,Nat.max_eq_right le]

end Gamelib.Timed
