import Gamelib.Simulation.LagCompensation

/-! Retire expired or missing commands on one authenticated ordered stream. -/

namespace Gamelib

/-- Persist this cursor on the server with the effects of accepted commands.
Use one server clock for arrival timestamps and timeouts. -/
structure StreamRecovery where
  expected : Nat := 0
  gapSince : Option Nat := none
  deriving DecidableEq, Repr

namespace StreamRecovery
open LagCompensation
variable {A S E : Type} (cursor : StreamRecovery)

/-- Reconnect to a trusted server cursor. Retain pending commands at or
above the expected serial in caller order. Duplicate retries remain subject
to the server's serial check. -/
def reconnect (pending : List (Packet A)) : List (Packet A) :=
  pending.filter fun p => cursor.expected ≤ p.serial

theorem mem_reconnect (pending : List (Packet A)) (p : Packet A) :
    p ∈ cursor.reconnect pending ↔ p ∈ pending ∧ cursor.expected ≤ p.serial := by
  simp [reconnect]

/-- Retire exactly one missing serial after the observed gap has lasted
at least `grace` ticks. Another skip needs fresh evidence of a gap. -/
def timeout? (now grace : Nat) : Option StreamRecovery :=
  if cursor.gapSince.any (fun start => start + grace ≤ now) then
    some ⟨cursor.expected + 1,none⟩
  else none

theorem timeout?_iff (now grace : Nat) (after : StreamRecovery) :
    cursor.timeout? now grace = some after ↔
      (∃ t, cursor.gapSince = some t ∧ t + grace ≤ now) ∧ after = ⟨cursor.expected+1,none⟩ := by
  cases h : cursor.gapSince <;> simp [timeout?,h,eq_comm]

variable (rewind : Nat) (history : Nat → Option S) (judge : S → A → Option E)
  (now : Nat) (packet : Packet A)

/-- Pass the updated cursor to the next call even on error. An expired
expected packet retires without an effect. Stale serials take priority.
A higher serial starts a gap timer only when its timestamp is at or before
the current tick. Retry that packet after filling or timing out the gap.
All other errors keep the previous cursor. -/
def receive : StreamRecovery × Except Issue E :=
  match (LagCompensation.mk rewind .ordered).receive history judge now cursor.expected packet with
  | .ok (next,e) => (⟨next,none⟩,.ok e)
  | .error .expired => (⟨cursor.expected + 1,none⟩,.error .expired)
  | .error .gap =>
    if now < packet.tick then (cursor,.error .future)
    else ({cursor with gapSince := some (cursor.gapSince.getD now)},.error .gap)
  | .error issue => (cursor,.error issue)

/-- A future packet can neither start a gap timer nor reset an existing one. -/
theorem receive_future (future : now < packet.tick) :
    cursor.receive rewind history judge now packet =
      (cursor,.error (if packet.serial < cursor.expected then .stale else .future)) := by
  by_cases stale : packet.serial < cursor.expected
  · simp [receive,LagCompensation.receive,stale]
  by_cases gap : cursor.expected < packet.serial <;>
    simp [receive,LagCompensation.receive,stale,gap,future]

/-- Every emitted effect came from an accepted in-order command. -/
theorem receive_ok_iff (after : StreamRecovery) (e : E) :
    cursor.receive rewind history judge now packet = (after,.ok e) ↔
      after = ⟨cursor.expected+1,none⟩ ∧
      (LagCompensation.mk rewind .ordered).receive history judge now cursor.expected packet =
        .ok (cursor.expected+1,e) := by
  unfold receive
  split
  · rename_i next value ok
    have h := (LagCompensation.receive_ok_iff ..).mp ok
    have eq := h.2.1 rfl
    have advance := h.2.2.2.2.1
    rw [ok]
    simp [advance,eq,eq_comm]
  all_goals simp_all <;> split <;> simp

theorem receive_progress :
    let result := cursor.receive rewind history judge now packet
    result.1.expected = cursor.expected ∨
      (result.1 = ⟨cursor.expected+1,none⟩ ∧
        packet.serial = cursor.expected ∧ (result.2.toOption.isSome ∨ result.2 = .error .expired)) := by
  unfold receive
  split
  · rename_i next value ok
    have h := (LagCompensation.receive_ok_iff ..).mp ok
    simp [h.2.2.2.2.1,h.2.1 rfl]
    rfl
  · rename_i bad
    have eq : packet.serial = cursor.expected := by
      unfold LagCompensation.receive at bad
      split at bad
      · simp at bad
      split at bad
      · simp at bad
      simp_all
      omega
    simp [eq]
  all_goals first | exact Or.inl rfl | split <;> exact Or.inl rfl

end StreamRecovery
end Gamelib
