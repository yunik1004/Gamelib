import Gamelib.Verification.Save.Basic

/-! Check a caller's restoration requirements even when states lack decidable equality. -/

namespace Gamelib.SaveCodec

/-- Preserve the stored data on either failure. On rejection, include the decoded
state and the caller's explanation. -/
inductive RestoreIssue (S D I : Type) where
  | unreadable (data : D)
  | rejected (data : D) (restored : S) (issue : I)
  deriving Repr, DecidableEq

variable {S D I A E : Type} (codec : SaveCodec S D) (game : System S A E)
  (canSave : S → Bool) (check : S → S → Option I)

/-- Encode and decode once. Call the check with the original state first and
the restored state second. A check that returns none accepts the restoration. -/
def checkRestore (s : S) : Option (RestoreIssue S D I) :=
  let data := codec.encode s
  match codec.decode data with
  | none => some (.unreadable data)
  | some t => (check s t).map (.rejected data t ·)

theorem checkRestore_eq_none_iff (s : S) :
    codec.checkRestore check s = none ↔
      ∃ t, codec.decode (codec.encode s) = some t ∧ check s t = none := by
  simp only [checkRestore]
  cases codec.decode (codec.encode s) <;> simp

theorem checkRestore_unreadable_iff (s : S) (data : D) :
    codec.checkRestore check s = some (.unreadable data) ↔
      codec.encode s = data ∧ codec.decode data = none := by
  simp only [checkRestore]
  cases h : codec.decode (codec.encode s) <;> simp [Option.map_eq_some_iff] <;> grind

theorem checkRestore_rejected_iff (s : S) (data : D) (t : S) (issue : I) :
    codec.checkRestore check s = some (.rejected data t issue) ↔
      codec.encode s = data ∧ codec.decode data = some t ∧ check s t = some issue := by
  simp only [checkRestore]
  cases h : codec.decode (codec.encode s) <;> simp [Option.map_eq_some_iff] <;> grind

/-- Every reachable state where saving is allowed reloads and passes the check. -/
def Restores : Prop :=
  ∀ s, game.Reachable s → canSave s → codec.checkRestore check s = none

theorem restores_of_lossless (ok : codec.Lossless game canSave)
    (refl : ∀ s, check s s = none) : codec.Restores game canSave check := by
  intro s reachable allowed
  exact (codec.checkRestore_eq_none_iff check s).mpr ⟨s,ok s reachable allowed,refl s⟩

variable [DecidableEq S]

/-- Reject any change to the state. -/
def checkExact (s t : S) : Option Unit := if s = t then none else some ()

theorem checkRestore_exact (s : S) :
    codec.checkRestore checkExact s = (codec.diagnose s).map (fun
      | .unreadable data => .unreadable data
      | .changed data t => .rejected data t ()) := by
  simp only [checkRestore,diagnose]
  cases codec.decode (codec.encode s) with
  | none => rfl
  | some t => by_cases h : s = t <;> simp [checkExact,h]

theorem restores_exact_iff :
    codec.Restores game canSave checkExact ↔ codec.Lossless game canSave := by
  simp only [Restores,Lossless,checkRestore_exact,Option.map_eq_none_iff,diagnose_iff]

end Gamelib.SaveCodec
