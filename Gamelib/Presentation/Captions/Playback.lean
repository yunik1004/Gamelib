import Gamelib.Presentation.Captions.Durations
import Gamelib.Time.Voices.Measurement

/-! Audit captions against a completed trace or simulated voice pool. -/

namespace Gamelib.Caption
open VoicePool

variable {I T C : Type}
variable (rows : List (Caption C))
variable [DecidableEq I] (pool : VoicePool T) (bus : I) (bookings : List (Booking I T))
    (required : Voice T → Bool) (lead linger : Nat)

section Trace
variable (trace : List (Frame T))

/-- Check captions against a completed playback trace using original booking indices. -/
def auditTrace :=
  auditDurations rows (traceDurations bus bookings trace) (·.slot.start) required lead linger

variable (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
include path

theorem auditTrace_iff :
    (auditTrace rows bus bookings required lead linger trace).ok ↔
    ((∀ v ∈ requests bus bookings, required v → ∀ t, v ∈ snapshot trace t →
      ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t) ∧
    ∀ c ∈ rows, ∃ p ∈ traceDurations bus bookings trace,
      p.1.index = c.booking ∧ 0 < p.2 ∧ p.1.slot.start ≤ c.slot.start + lead ∧
      c.slot.stop ≤ p.1.slot.start + p.2 + linger) := by
  have eq := auditDurations_iff rows (traceDurations bus bookings trace)
    (·.slot.start) required lead linger (fun v t => v ∈ snapshot trace t)
    (fun m t => (path.duration_iff bus bookings m t).symm)
  rw [traceDurations_order] at eq
  exact eq

theorem gapTrace_spec {i t : Nat}
    (h : (i,t) ∈ (auditTrace rows bus bookings required lead linger trace).gaps) :
    ∃ v ∈ requests bus bookings, v.index = i ∧ required v ∧
      v ∈ snapshot trace t ∧
      (∀ c ∈ rows, c.booking = i → ¬c.slot.active t) ∧
      ∀ u, u < t → v ∈ snapshot trace u →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u := by
  have gap := gapDurations_spec rows (traceDurations bus bookings trace)
    (·.slot.start) required lead linger (fun v u => v ∈ snapshot trace u)
    (fun m u => (path.duration_iff bus bookings m u).symm) h
  rw [traceDurations_order] at gap
  exact gap

end Trace

/-- Check caption timing over each occurrence's entire playback. -/
def audit : Report C :=
  auditDurations rows (pool.durations bus bookings) (·.slot.start) required lead linger

/-- Every required playing voice has a caption, and every caption belongs to
an audible occurrence on the selected bus within the permitted margins. -/
def Aligned : Prop :=
  (∀ v ∈ requests bus bookings, required v → ∀ t, v ∈ pool.playingAt bus bookings t →
    ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t) ∧
  ∀ c ∈ rows, ∃ p ∈ pool.durations bus bookings,
    p.1.index = c.booking ∧ 0 < p.2 ∧ p.1.slot.start ≤ c.slot.start + lead ∧
    c.slot.stop ≤ p.1.slot.start + p.2 + linger

theorem audit_iff :
    (audit rows pool bus bookings required lead linger).ok ↔
    Aligned rows pool bus bookings required lead linger :=
  auditTrace_iff rows bus bookings required lead linger _ (pool.follows_frames bus bookings)

/-- A gap identifies the first audible tick without a caption for that occurrence. -/
theorem gap_spec {i t : Nat}
    (h : (i,t) ∈ (audit rows pool bus bookings required lead linger).gaps) :
    ∃ v ∈ requests bus bookings, v.index = i ∧ required v ∧
      v ∈ pool.playingAt bus bookings t ∧
      (∀ c ∈ rows, c.booking = i → ¬c.slot.active t) ∧
      ∀ u, u < t → v ∈ pool.playingAt bus bookings u →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u :=
  gapTrace_spec rows bus bookings required lead linger _ (pool.follows_frames bus bookings) h

/-- Changing content alone preserves all timing diagnostics and their order. -/
theorem audit_map {D : Type} (f : Caption C → D) :
    let change := fun r : Caption C => (⟨r.booking,f r,r.slot⟩ : Caption D)
    let original := audit rows pool bus bookings required lead linger
    audit (rows.map change) pool bus bookings required lead linger =
      ⟨original.gaps,original.outside.map change⟩ := by
  exact auditDurations_map _ _ _ _ _ _ f

end Gamelib.Caption
