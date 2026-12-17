/-! Validate one player's sequenced commands against authoritative snapshots at integer ticks. -/

namespace Gamelib.LagCompensation

/-- Ordered commands require every serial in sequence. Latest-value updates
can skip missing packets. Neither policy accepts an older serial twice. -/
inductive Delivery
  | ordered
  | latest
  deriving Repr, DecidableEq

/-- A command from an authenticated stream. The caller converts its timestamp
to the server clock before validation. Serials increase without wrapping. -/
structure Packet (A : Type) where
  serial : Nat
  tick : Nat
  action : A
  deriving Repr, DecidableEq

inductive Issue
  | stale
  | gap
  | future
  | expired
  | missing
  | rejected
  deriving Repr, DecidableEq

end Gamelib.LagCompensation

namespace Gamelib

/-- Maximum age in ticks, inclusive, and serial policy for one input stream. -/
structure LagCompensation where
  rewind : Nat
  delivery : LagCompensation.Delivery
  deriving Repr, DecidableEq

namespace LagCompensation

variable {S A E : Type} (policy : LagCompensation) (history : Nat → Option S)
  (judge : S → A → Option E) (now expected : Nat) (packet : Packet A)

/-- Check serials first, then age, then the exact snapshot. Return the next
expected serial and the verdict for the caller to apply to the live state.
Errors leave the cursor unchanged. A valid miss can be a verdict such as
`some false`, while `none` rejects the command and permits a retry. -/
def receive : Except Issue (Nat × E) :=
  if packet.serial < expected then .error .stale
  else if policy.delivery = .ordered ∧ expected < packet.serial then .error .gap
  else if now < packet.tick then .error .future
  else if packet.tick + policy.rewind < now then .error .expired
  else match history packet.tick with
    | none => .error .missing
    | some state =>
      match judge state packet.action with
      | none => .error .rejected
      | some verdict => .ok (packet.serial + 1, verdict)

theorem receive_ok_iff (next : Nat) (verdict : E) :
    policy.receive history judge now expected packet = .ok (next,verdict) ↔
      expected ≤ packet.serial ∧ (policy.delivery = .ordered → packet.serial = expected) ∧
      packet.tick ≤ now ∧ now ≤ packet.tick + policy.rewind ∧
      next = packet.serial + 1 ∧
      ∃ state, history packet.tick = some state ∧ judge state packet.action = some verdict := by
  unfold receive
  split
  · simp; omega
  split
  · simp; grind
  split
  · simp; omega
  split
  · simp; omega
  split
  · simp_all
  split <;> simp_all <;> grind

/-- A successful delivery prevents later acceptance of its serial or any
earlier one, even when the snapshot or clock changes. -/
theorem receive_stale {next : Nat} {verdict : E}
    (ok : policy.receive history judge now expected packet = .ok (next,verdict))
    (later : Nat → Option S) (tick : Nat) (other : Packet A) (old : other.serial ≤ packet.serial) :
    policy.receive later judge tick next other = .error .stale := by
  have eq := ((policy.receive_ok_iff history judge now expected packet next verdict).mp ok).2.2.2.2.1
  unfold receive
  exact ite_eq_left (show other.serial < next by omega)

end LagCompensation
end Gamelib
