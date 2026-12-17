import Gamelib.Time.Order.Index
import Gamelib.Time.Settings.Basic
import Gamelib.Time.Settings.Cursor

/-! Index assignments for repeated seeks in either direction. -/

namespace Gamelib.Timed

variable {S : Type}

private def asSetting (initial : S) (cur : TimeOrder.Cursor (Timed Nat S)) : Cursor S :=
  ⟨(cur.latest?.map Timed.event).getD initial,cur.remaining⟩

structure SettingIndex (S : Type) where
  lookup : Nat → Cursor S

/-- Sort and index once for repeated queries, including seeks in reverse time. -/
@[noinline] def prepare (initial : S) (changes : Timeline Nat S) : SettingIndex S :=
  let idx := TimeOrder.prepare Timed.atTime changes
  ⟨fun t => asSetting initial (idx.lookup t)⟩

theorem prepare_eq (initial : S) (changes : Timeline Nat S) (t : Nat) :
    (prepare initial changes).lookup t =
      ⟨valueAt initial changes t,(changes.mergeSort noLater).filter (t < ·.atTime)⟩ := by
  simp only [prepare,TimeOrder.prepare_eq]
  rfl

private theorem advance_asSetting (initial : S) (cur : TimeOrder.Cursor (Timed Nat S)) (b : Nat) :
    (asSetting initial cur).advance b =
      Prod.map id (asSetting initial) (cur.advance atTime b) := by
  simp only [Cursor.advance,asSetting,TimeOrder.Cursor.advance,Prod.map,id_eq,drain,TimeOrder.drain]
  cases (cur.remaining.takeWhile (fun x => decide (x.atTime ≤ b))).getLast? <;> rfl

/-- The first batch includes all assignments through the tick, in stable order. -/
theorem start_advance (initial : S) (changes : Timeline Nat S) (through : Nat) :
    (Cursor.start initial changes).advance through =
      ((changes.mergeSort noLater).filter (·.atTime ≤ through),
        (prepare initial changes).lookup through) := by
  rw [prepare_eq,Cursor.advance,Cursor.start,drain_spec _ (TimeOrder.sort_ordered atTime changes)]
  rfl

/-- Forward playback yields the same value and pending writes as a fresh lookup. -/
theorem prepare_advance (initial : S) (changes : Timeline Nat S) (a b : Nat) (le : a ≤ b) :
    ((prepare initial changes).lookup a).advance b =
      (between (changes.mergeSort noLater) a b,(prepare initial changes).lookup b) := by
  simp only [prepare,advance_asSetting,TimeOrder.prepare_advance _ _ _ _ le]
  rfl

theorem start_through (initial : S) (xs : Timeline Nat S) (t : Nat) :
    (Cursor.start initial xs).through t = (prepare initial xs).lookup t :=
  congrArg Prod.snd (start_advance initial xs t)

end Gamelib.Timed
