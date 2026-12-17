import Gamelib.Verification.Save.Storage

/-! Recover a save from the durable record when the session copy fails validation. -/

namespace Gamelib.SaveSlot

/-- A fallback retains the error that caused the rollback. On rejection each
missing error corresponds to an absent record. -/
inductive Recovery (E S : Type) where
  | empty
  | loaded (state : S)
  | fallback (temporaryError : E) (state : S)
  | rejected (temporaryError durableError : Option E)
  deriving Repr, DecidableEq

variable {D E S : Type} (slot : SaveSlot D) (decode : D → Except E S)

/-- Try the session copy first. Consult the durable record only when the
session copy is absent or invalid. Leave both records untouched. -/
def recover : Recovery E S :=
  match slot.temporary.map decode with
  | some (.ok state) => .loaded state
  | some (.error e) =>
    match slot.durable.map decode with
    | none => .rejected (some e) none
    | some (.error d) => .rejected (some e) (some d)
    | some (.ok state) => .fallback e state
  | none =>
    match slot.durable.map decode with
    | none => .empty
    | some (.error d) => .rejected none (some d)
    | some (.ok state) => .loaded state

theorem recover_empty_iff :
    slot.recover decode = .empty ↔ slot.temporary = none ∧ slot.durable = none := by
  unfold recover
  split <;> try split
  all_goals simp_all <;> grind

/-- A load without rollback decodes exactly the record selected by `read`. -/
theorem recover_loaded_iff (state : S) :
    slot.recover decode = .loaded state ↔ slot.read.map decode = some (.ok state) := by
  cases ht : slot.temporary with
  | none =>
    simp only [recover,read,ht,Option.map_none,Option.or]
    cases slot.durable.map decode with
    | none => simp
    | some r => cases r <;> simp
  | some t =>
    cases h : decode t <;> simp [recover,read,ht,Option.or,h]
    split <;> simp

theorem recover_fallback_iff (e : E) (state : S) :
    slot.recover decode = .fallback e state ↔
      slot.temporary.map decode = some (.error e) ∧
      slot.durable.map decode = some (.ok state) := by
  unfold recover
  split <;> try split
  all_goals grind

theorem recover_rejected_iff (t d : Option E) :
    slot.recover decode = .rejected t d ↔
      (t ≠ none ∨ d ≠ none) ∧ slot.temporary.map decode = t.map Except.error ∧
      slot.durable.map decode = d.map Except.error := by
  unfold recover
  cases t <;> cases d <;> simp only [Option.map] <;> split <;> try split
  all_goals grind

/-- Restarting after a fallback loads the same state without the session error. -/
theorem restart_of_fallback {e : E} {state : S}
    (h : slot.recover decode = .fallback e state) :
    slot.restart.recover decode = .loaded state := by
  rw [recover_loaded_iff,read_restart]
  exact ((slot.recover_fallback_iff decode e state).mp h).2

end Gamelib.SaveSlot
