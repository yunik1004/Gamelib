import Gamelib.Verification.Save.Migration

/-! Check progress and exact reload of a converted save before returning the new data. -/

namespace Gamelib.Migration

/-- The first failed stage of converting a stored value. -/
inductive ConversionIssue (S T R : Type) where
  | unreadableSource
  | unsupported (old : S)
  | progress (old : S) (loaded : T)
  | unreadableTarget (encoded : R)
  | changedTarget (encoded : R) (expected actual : T)
  deriving Repr, DecidableEq

variable {S A E T B F D R : Type} [DecidableEq T] (m : Migration S A E T B F)
  (source : SaveCodec S D) (target : SaveCodec T R)

/-- Convert a decoded state and check retained progress before encoding it.
Reject an unreadable target or any change to the converted state on reload. -/
def checkedWrite (old : S) : Except (ConversionIssue S T R) R :=
  match m.load old with
  | none => .error (.unsupported old)
  | some loaded =>
    if m.preserves old loaded then
      let encoded := target.encode loaded
      match target.decode encoded with
      | none => .error (.unreadableTarget encoded)
      | some actual =>
        if loaded = actual then .ok encoded
        else .error (.changedTarget encoded loaded actual)
    else .error (.progress old loaded)

theorem checkedWrite_ok_iff (old : S) (result : R) :
    m.checkedWrite target old = .ok result ↔
      ∃ loaded, m.load old = some loaded ∧ m.preserves old loaded ∧
        target.encode loaded = result ∧ target.decode result = some loaded := by
  unfold checkedWrite
  grind

/-- Read arbitrary source data and check progress before writing the migrated state.
Return the new data only if decoding it recovers that state exactly. This check
does not test whether the player can resume a particular action sequence. -/
def checkedConvert (data : D) : Except (ConversionIssue S T R) R :=
  match source.decode data with
  | none => .error .unreadableSource
  | some old => m.checkedWrite target old

theorem checkedConvert_ok_iff (data : D) (result : R) :
    m.checkedConvert source target data = .ok result ↔
      ∃ old loaded, source.decode data = some old ∧ m.load old = some loaded ∧
        m.preserves old loaded ∧ target.encode loaded = result ∧
        target.decode result = some loaded := by
  cases h : source.decode data <;> simp [checkedConvert,h,checkedWrite_ok_iff]

theorem convertSave_of_checkedConvert {data : D} {result : R}
    (ok : m.checkedConvert source target data = .ok result) :
    m.convertSave source target data = some result := by
  obtain ⟨old,loaded,read,load,_,rfl,_⟩ := (m.checkedConvert_ok_iff source target data result).mp ok
  simp [convertSave,read,load]

theorem checkedConvert_error_iff (data : D) (issue : ConversionIssue S T R) :
    m.checkedConvert source target data = .error issue ↔
      match issue with
      | .unreadableSource => source.decode data = none
      | .unsupported old => source.decode data = some old ∧ m.load old = none
      | .progress old loaded => source.decode data = some old ∧ m.load old = some loaded ∧
          m.preserves old loaded = false
      | .unreadableTarget encoded =>
        ∃ old loaded, source.decode data = some old ∧ m.load old = some loaded ∧
          m.preserves old loaded ∧ target.encode loaded = encoded ∧ target.decode encoded = none
      | .changedTarget encoded expected actual =>
        ∃ old, source.decode data = some old ∧ m.load old = some expected ∧
          m.preserves old expected ∧ target.encode expected = encoded ∧
          target.decode encoded = some actual ∧ expected ≠ actual := by
  unfold checkedConvert checkedWrite
  cases issue <;> grind

end Gamelib.Migration
