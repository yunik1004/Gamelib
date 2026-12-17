import Gamelib.Simulation.Dynamics.Reachability

namespace Gamelib

/-- The caller supplies the stored representation and both sides of the format. -/
structure SaveCodec (S Data : Type) where
  encode : S → Data
  decode : Data → Option S

namespace SaveCodec
variable {S D A E : Type} (codec : SaveCodec S D) (game : System S A E)
  (canSave : S → Bool)

/-- Decode a stored record for recovery. On failure, return the original
record so callers can identify the unreadable data. -/
def readChecked (data : D) : Except D S :=
  match codec.decode data with
  | some s => .ok s
  | none => .error data

@[simp] theorem readChecked_toOption (data : D) :
    (codec.readChecked data).toOption = codec.decode data := by
  cases h : codec.decode data <;> simp [readChecked,h,Except.toOption]

theorem readChecked_ok_iff (data : D) (s : S) :
    codec.readChecked data = .ok s ↔ codec.decode data = some s := by
  cases h : codec.decode data <;> simp [readChecked,h]

theorem readChecked_error_iff (data raw : D) :
    codec.readChecked data = .error raw ↔ codec.decode data = none ∧ data = raw := by
  cases h : codec.decode data <;> simp [readChecked,h]

inductive Issue (S D : Type) where
  | unreadable (data : D)
  | changed (data : D) (restored : S)
  deriving Repr, DecidableEq

def Lossless : Prop :=
  ∀ s, game.Reachable s → canSave s → codec.decode (codec.encode s) = some s

theorem injective (ok : codec.Lossless game canSave) {s t : S}
    (rs : game.Reachable s) (rt : game.Reachable t) (hs : canSave s) (ht : canSave t)
    (same : codec.encode s = codec.encode t) : s = t := by
  have eq := ok s rs hs
  rw [same,ok t rt ht] at eq
  exact (Option.some.inj eq).symm

variable [DecidableEq S]

def diagnose (s : S) : Option (Issue S D) :=
  let data := codec.encode s
  match codec.decode data with
  | none => some (.unreadable data)
  | some t => if s = t then none else some (.changed data t)

theorem diagnose_iff (s : S) :
    codec.diagnose s = none ↔ codec.decode (codec.encode s) = some s := by
  unfold diagnose
  cases h : codec.decode (codec.encode s) <;> simp [h,eq_comm]

theorem diagnose_unreadable_iff (s : S) (data : D) :
    codec.diagnose s = some (.unreadable data) ↔
      codec.encode s = data ∧ codec.decode data = none := by
  simp only [diagnose]
  cases h : codec.decode (codec.encode s) with
  | none => simp; grind
  | some t => by_cases ht : s = t <;> simp [ht] <;> grind

theorem diagnose_changed_iff (s : S) (data : D) (t : S) :
    codec.diagnose s = some (.changed data t) ↔
      codec.encode s = data ∧ codec.decode data = some t ∧ s ≠ t := by
  simp only [diagnose]
  cases h : codec.decode (codec.encode s) with
  | none => simp; grind
  | some u => by_cases ht : s = u <;> simp [ht] <;> grind

end SaveCodec
end Gamelib
