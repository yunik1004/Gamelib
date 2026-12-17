import Gamelib.Presentation.CaptionGain.Audit

/-! Check minimum playback and caption timing for a priority pool or a recorded mix. -/

namespace Gamelib.Caption
open VoicePool

variable {I T C : Type} [DecidableEq I] (rows : List (Caption C))
  (pool : VoicePool T) (bus : I) (bookings : List (Booking I T))
  (fade : Voice T → Fade) (level : Voice T → Rat)
  (required : Voice T → Bool) (lead linger : Nat)

/-- A playback failure for one booking. The maximum assumes uninterrupted playback. -/
structure Shortfall where
  booking : Nat
  played : Nat
  qualifying : Nat
  requested : Nat
  maximum : Nat
  deriving Repr, DecidableEq

structure PlaybackReport (C : Type) where
  shortfalls : List Shortfall
  timing : Report C
  deriving Repr

def PlaybackReport.ok (r : PlaybackReport C) := r.shortfalls.isEmpty && r.timing.ok

variable (need : Voice T → Nat)

/-- Check minimum playback and caption coverage from previously measured durations.
Each pair gives the original voice and the number of ticks played from its start.
Include rejected voices with zero ticks so their playback minimums are checked. -/
def auditPlaybackDurations (ds : List (Voice T × Nat)) : PlaybackReport C :=
  let count := fun (v : Voice T) n => (fade v).gainTicks v.slot (level v) n
  let qualified := ds.map fun (v,n) => (v,count v n)
  let misses := (ds.filter fun (v,n) => count v n < need v).map fun (v,n) =>
    (⟨v.index,n,count v n,need v,count v (v.slot.stop - v.slot.start)⟩ : Shortfall)
  ⟨misses,auditDurations rows qualified (gainStart fade level) required lead linger⟩

-- Share the qualifying count between the playback and timing reports.
private def auditMeasured (ds : List (Voice T × Nat)) : PlaybackReport C :=
  let count := fun (v : Voice T) n => (fade v).gainTicks v.slot (level v) n
  let measured := ds.map fun (v,n) => (v,n,count v n)
  let qualified := measured.map fun (v,_,q) => (v,q)
  let misses := (measured.filter fun (v,_,q) => q < need v).map fun (v,n,q) =>
    (⟨v.index,n,q,need v,count v (v.slot.stop - v.slot.start)⟩ : Shortfall)
  ⟨misses,auditDurations rows qualified (gainStart fade level) required lead linger⟩

@[csimp] private theorem auditMeasured_eq : @auditPlaybackDurations = @auditMeasured := by
  funext T C rows fade level required lead linger need ds
  simp [auditPlaybackDurations,auditMeasured,List.filter_map,List.map_map,Function.comp_def]

/-- A shortfall records a measured voice with too few ticks at or above the gain threshold.
The minimum applies even when the voice needs no caption. -/
theorem durationShortfall_iff (ds : List (Voice T × Nat)) (s : Shortfall) :
    s ∈ (auditPlaybackDurations rows fade level required lead linger need ds).shortfalls ↔
    ∃ v n, (v,n) ∈ ds ∧
      let count := (fade v).gainTicks v.slot (level v)
      count n < need v ∧ s = ⟨v.index,n,count n,need v,count (v.slot.stop - v.slot.start)⟩ := by
  simp [auditPlaybackDurations,and_assoc,eq_comm]

/-- The same qualifying ticks determine both playback minimums and caption timing. -/
theorem auditPlaybackDurations_iff (ds : List (Voice T × Nat)) :
    let qualified := ds.map fun (v,n) => (v,(fade v).gainTicks v.slot (level v) n)
    (auditPlaybackDurations rows fade level required lead linger need ds).ok ↔
      (∀ p ∈ qualified, need p.1 ≤ p.2) ∧
      (auditDurations rows qualified (gainStart fade level) required lead linger).ok := by
  dsimp only
  simp only [List.forall_mem_map]
  simp [PlaybackReport.ok,auditPlaybackDurations,List.filter_eq_nil_iff]

/-- Check playback minimums and caption timing against the same voice trace.
The minimum applies independently of the predicate selecting captioned voices. -/
def auditPlayback :=
  auditPlaybackDurations rows fade level required lead linger need (pool.durations bus bookings)

theorem playbackShortfall_iff (s : Shortfall) :
    s ∈ (auditPlayback rows pool bus bookings fade level required lead linger need).shortfalls ↔
    ∃ v n, (v,n) ∈ pool.durations bus bookings ∧
      (fade v).gainTicks v.slot (level v) n < need v ∧
      s = ⟨v.index,n,(fade v).gainTicks v.slot (level v) n,need v,
        (fade v).gainTicks v.slot (level v) (v.slot.stop - v.slot.start)⟩ :=
  durationShortfall_iff rows fade level required lead linger need (pool.durations bus bookings) s

theorem auditPlayback_iff :
    (auditPlayback rows pool bus bookings fade level required lead linger need).ok ↔
      pool.Meets bus bookings (gainMinimum fade level need) ∧
        (auditGain rows pool bus bookings fade level required lead linger).ok := by
  rw [meets_gainMinimum_iff]
  exact auditPlaybackDurations_iff rows fade level required lead linger need (pool.durations bus bookings)

section Mix
variable (volume threshold : Voice T → Rat) (trace : List (Frame T))

private def target (v : Voice T) := Fade.levelFor (volume v) (threshold v)

/-- Check minimum playback and caption timing after per-voice volume and fades.
The volume is constant throughout one booking. -/
def auditMix :=
  auditPlaybackDurations rows fade (target volume threshold) required lead linger need
    (traceDurations bus bookings trace)

theorem mixShortfall_iff (s : Shortfall) :
    s ∈ (auditMix rows bus bookings fade required lead linger need volume threshold trace).shortfalls ↔
    ∃ v n, (v,n) ∈ traceDurations bus bookings trace ∧
      let count := (fade v).gainTicks v.slot (Fade.levelFor (volume v) (threshold v))
      count n < need v ∧ s = ⟨v.index,n,count n,need v,count (v.slot.stop - v.slot.start)⟩ :=
  durationShortfall_iff rows fade (target volume threshold) required lead linger need
    (traceDurations bus bookings trace) s

variable (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
include path

theorem auditMix_iff :
    let level := fun v => Fade.levelFor (volume v) (threshold v)
    let ds := traceGainDurations bus bookings fade level trace
    (auditMix rows bus bookings fade required lead linger need volume threshold trace).ok ↔
    (∀ p ∈ ds, need p.1 ≤ p.2) ∧
    (∀ v ∈ requests bus bookings, required v → ∀ t, v ∈ snapshot trace t →
      threshold v ≤ (fade v).scaledGain v.slot (volume v) t →
        ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t) ∧
    ∀ c ∈ rows, ∃ p ∈ ds,
      let start := p.1.slot.start + (fade p.1).riseTicks p.1.slot (level p.1)
      p.1.index = c.booking ∧ 0 < p.2 ∧ start ≤ c.slot.start + lead ∧
        c.slot.stop ≤ start + p.2 + linger := by
  have timing := auditGainTrace_iff rows bus bookings fade (target volume threshold)
    required lead linger trace path
  refine (auditPlaybackDurations_iff rows fade (target volume threshold) required lead linger need
    (traceDurations bus bookings trace)).trans ?_
  apply and_congr_right
  intro _
  simpa only [target,Fade.levelFor_iff, and_imp] using! timing

theorem mixGap_spec {i t : Nat}
    (h : (i,t) ∈ (auditMix rows bus bookings fade required lead linger need volume threshold trace).timing.gaps) :
    ∃ v ∈ requests bus bookings, v.index = i ∧ required v ∧
      (v ∈ snapshot trace t ∧ threshold v ≤ (fade v).scaledGain v.slot (volume v) t) ∧
      (∀ c ∈ rows, c.booking = i → ¬c.slot.active t) ∧
      ∀ u, u < t → v ∈ snapshot trace u ∧ threshold v ≤ (fade v).scaledGain v.slot (volume v) u →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u := by
  simpa only [target,Fade.levelFor_iff] using
    gainGapTrace_spec rows bus bookings fade (target volume threshold) required lead linger trace path h

end Mix
end Gamelib.Caption
