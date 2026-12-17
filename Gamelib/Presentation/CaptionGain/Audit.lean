import Gamelib.Presentation.Captions.Playback
import Gamelib.Time.Fade.Voices

/-! Audit caption coverage at a gain threshold on a voice pool or a playback trace. -/

namespace Gamelib.Caption
open VoicePool

variable {I T C : Type} [DecidableEq I] (rows : List (Caption C))
  (pool : VoicePool T) (bus : I) (bookings : List (Booking I T))
  (fade : Voice T → Fade) (level : Voice T → Rat)
  (required : Voice T → Bool) (lead linger : Nat)

/-- Check caption coverage and margins against an existing playback trace.
The caller supplies the same bookings and bus used to generate the trace. -/
def auditGainTrace (trace : List (Frame T)) : Report C :=
  auditDurations rows (traceGainDurations bus bookings fade level trace) (gainStart fade level)
    required lead linger

theorem auditGainTrace_iff (trace : List (Frame T))
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace) :
    (auditGainTrace rows bus bookings fade level required lead linger trace).ok ↔
      (∀ v ∈ requests bus bookings, required v → ∀ t, v ∈ snapshot trace t ∧
        level v ≤ (fade v).gain v.slot t →
        ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t) ∧
      ∀ c ∈ rows, ∃ p ∈ traceGainDurations bus bookings fade level trace,
        p.1.index = c.booking ∧ 0 < p.2 ∧ gainStart fade level p.1 ≤ c.slot.start + lead ∧
          c.slot.stop ≤ gainStart fade level p.1 + p.2 + linger := by
  have spec := auditDurations_iff rows (traceGainDurations bus bookings fade level trace)
    (gainStart fade level) required lead linger
    (fun v t => v ∈ snapshot trace t ∧ level v ≤ (fade v).gain v.slot t)
    (fun m t => path.gainDurations_iff bus bookings fade level m t)
  rw [traceGainDurations_order] at spec
  exact spec

/-- Apply coverage and timing margins to the part of each playing voice
that reaches its gain threshold. -/
def auditGain : Report C :=
  auditDurations rows (pool.gainDurations bus bookings fade level) (gainStart fade level)
    required lead linger

theorem auditGain_iff :
    (auditGain rows pool bus bookings fade level required lead linger).ok ↔
      (∀ v ∈ requests bus bookings, required v → ∀ t, v ∈ pool.playingAt bus bookings t ∧
        level v ≤ (fade v).gain v.slot t →
        ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t) ∧
      ∀ c ∈ rows, ∃ p ∈ pool.gainDurations bus bookings fade level,
        let start := p.1.slot.start + (fade p.1).riseTicks p.1.slot (level p.1)
        p.1.index = c.booking ∧ 0 < p.2 ∧ start ≤ c.slot.start + lead ∧
          c.slot.stop ≤ start + p.2 + linger := by
  exact auditGainTrace_iff rows bus bookings fade level required lead linger _
    (pool.follows_frames bus bookings)

theorem auditGainTrace_frames :
    auditGainTrace rows bus bookings fade level required lead linger (pool.frames bus bookings) =
      auditGain rows pool bus bookings fade level required lead linger := rfl

theorem gainGapTrace_spec (trace : List (Frame T))
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace) {i t : Nat}
    (h : (i,t) ∈ (auditGainTrace rows bus bookings fade level required lead linger trace).gaps) :
    ∃ v ∈ requests bus bookings, v.index = i ∧ required v ∧
      (v ∈ snapshot trace t ∧ level v ≤ (fade v).gain v.slot t) ∧
      (∀ c ∈ rows, c.booking = i → ¬c.slot.active t) ∧
      ∀ u, u < t → v ∈ snapshot trace u ∧ level v ≤ (fade v).gain v.slot u →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u := by
  rw [← traceGainDurations_order bus bookings fade level trace]
  exact gapDurations_spec _ _ _ _ _ _
    (fun v u => v ∈ snapshot trace u ∧ level v ≤ (fade v).gain v.slot u)
    (fun m u => path.gainDurations_iff bus bookings fade level m u) h

theorem gainGap_spec {i t : Nat}
    (h : (i,t) ∈ (auditGain rows pool bus bookings fade level required lead linger).gaps) :
    ∃ v ∈ requests bus bookings, v.index = i ∧ required v ∧
      (v ∈ pool.playingAt bus bookings t ∧ level v ≤ (fade v).gain v.slot t) ∧
      (∀ c ∈ rows, c.booking = i → ¬c.slot.active t) ∧
      ∀ u, u < t → v ∈ pool.playingAt bus bookings u ∧ level v ≤ (fade v).gain v.slot u →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u := by
  exact gainGapTrace_spec rows bus bookings fade level required lead linger _
    (pool.follows_frames bus bookings) h

theorem auditGain_map {D : Type} (f : Caption C → D) :
    let change := fun r : Caption C => (⟨r.booking,f r,r.slot⟩ : Caption D)
    let original := auditGain rows pool bus bookings fade level required lead linger
    auditGain (rows.map change) pool bus bookings fade level required lead linger =
      ⟨original.gaps,original.outside.map change⟩ :=
  auditDurations_map _ _ _ _ _ _ f

/-- Zero threshold preserves the entire original report, including diagnostic order. -/
theorem auditGainTrace_zero (trace : List (Frame T))
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace) :
    auditGainTrace rows bus bookings fade (fun _ => 0) required lead linger trace =
      auditTrace rows bus bookings required lead linger trace := by
  have eq : traceGainDurations bus bookings fade (fun _ => 0) trace =
      traceDurations bus bookings trace := by
    unfold traceGainDurations
    conv => rhs; rw [← List.map_id (traceDurations bus bookings trace)]
    apply List.map_congr_left
    rintro ⟨v,n⟩ m
    have bound := (traceDuration_spec bus bookings trace (fun f h u lost =>
      path.source (by simp) f h u (List.mem_append_right _ lost)) m).2.1
    simp only [id_eq,(fade v).gainTicks_zero v.slot n bound]
  have starts : gainStart fade (fun _ => 0) = fun v => v.slot.start := by
    funext v
    simp [gainStart]
  rw [auditGainTrace,eq,starts,auditTrace]

/-- Zero threshold preserves the entire original report, including diagnostic order. -/
theorem auditGain_zero :
    auditGain rows pool bus bookings fade (fun _ => 0) required lead linger =
      audit rows pool bus bookings required lead linger := by
  exact auditGainTrace_zero rows bus bookings fade required lead linger _
    (pool.follows_frames bus bookings)

end Gamelib.Caption
