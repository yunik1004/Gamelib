import Gamelib.Verification.Save.Restore

/-! Add a version and a caller-supplied payload checksum to a save format. -/

namespace Gamelib.SaveCodec

/-- Store the format version alongside the payload and its checksum. -/
structure Envelope (V D H : Type) where
  version : V
  payload : D
  checksum : H
  deriving Repr, DecidableEq

variable {S V D H A E I : Type} [DecidableEq V] [DecidableEq H]
  (codec : SaveCodec S D) (version : V) (digest : D → H)

/-- A failed envelope check, in validation order. The expected checksum comes
from the supplied payload, and the actual checksum comes from the record. -/
inductive EnvelopeIssue (V H : Type) where
  | version (expected actual : V)
  | checksum (expected actual : H)
  | unreadable
  deriving DecidableEq, Repr

/-- Stop at the first problem. A matching checksum alone does not guarantee
that the payload is well formed or unchanged. -/
def readEnvelope (record : Envelope V D H) : Except (EnvelopeIssue V H) S :=
  if record.version = version then
    let expected := digest record.payload
    if record.checksum = expected then
      match codec.decode record.payload with
      | none => .error .unreadable
      | some s => .ok s
    else .error (.checksum expected record.checksum)
  else .error (.version version record.version)

/-- Reject a different version before computing the checksum. Decode the payload
only if its checksum matches. Different payloads can have the same checksum. -/
def enveloped : SaveCodec S (Envelope V D H) where
  encode s :=
    let data := codec.encode s
    ⟨version,data,digest data⟩
  decode record := (codec.readEnvelope version digest record).toOption

theorem readEnvelope_error_iff (record : Envelope V D H) (reason : EnvelopeIssue V H) :
    codec.readEnvelope version digest record = .error reason ↔
      (record.version ≠ version ∧ reason = .version version record.version) ∨
      (record.version = version ∧ record.checksum ≠ digest record.payload ∧
        reason = .checksum (digest record.payload) record.checksum) ∨
      (record.version = version ∧ record.checksum = digest record.payload ∧
        codec.decode record.payload = none ∧ reason = .unreadable) := by
  by_cases hv : record.version = version <;> by_cases hd : record.checksum = digest record.payload <;>
    cases h : codec.decode record.payload <;> simp [readEnvelope,hv,hd,h,eq_comm]

theorem readEnvelope_ok_iff (record : Envelope V D H) (s : S) :
    codec.readEnvelope version digest record = .ok s ↔
      (codec.enveloped version digest).decode record = some s := by
  change _ ↔ (codec.readEnvelope version digest record).toOption = some s
  cases codec.readEnvelope version digest record <;> simp [Except.toOption]

theorem enveloped_encode (s : S) :
    (codec.enveloped version digest).encode s =
      ⟨version,codec.encode s,digest (codec.encode s)⟩ := rfl

theorem enveloped_decode_iff (record : Envelope V D H) (s : S) :
    (codec.enveloped version digest).decode record = some s ↔
      record.version = version ∧ record.checksum = digest record.payload ∧
        codec.decode record.payload = some s := by
  rw [← readEnvelope_ok_iff]
  by_cases hv : record.version = version <;> by_cases hd : record.checksum = digest record.payload <;>
    cases h : codec.decode record.payload <;> simp [readEnvelope,hv,hd,h]

/-- A fresh envelope preserves the inner decoder's result, including failure. -/
@[simp] theorem enveloped_decode_encode (s : S) :
    (codec.enveloped version digest).decode ((codec.enveloped version digest).encode s) =
      codec.decode (codec.encode s) := by
  cases h : codec.decode (codec.encode s) <;> simp [enveloped,readEnvelope,h,Except.toOption]

variable (game : System S A E) (canSave : S → Bool)

@[simp] theorem enveloped_lossless_iff :
    (codec.enveloped version digest).Lossless game canSave ↔ codec.Lossless game canSave := by
  simp only [Lossless,enveloped_decode_encode]

@[simp] theorem enveloped_restores_iff (check : S → S → Option I) :
    (codec.enveloped version digest).Restores game canSave check ↔
      codec.Restores game canSave check := by
  simp only [Restores,checkRestore_eq_none_iff,enveloped_decode_encode]

end Gamelib.SaveCodec
