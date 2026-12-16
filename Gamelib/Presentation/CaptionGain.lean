import Gamelib.Presentation.Captions
import Gamelib.Time.Fade
import Gamelib.Time.VoiceLimits

namespace Gamelib.Caption
open VoicePool

variable {I T C : Type} [DecidableEq I] (rows : List (Caption C))
  (pool : VoicePool T) (bus : I) (bookings : List (Booking I T))
  (fade : Voice T → Fade) (level : Voice T → Rat)
  (required : Voice T → Bool) (lead linger : Nat)

private def first (v : Voice T) :=
  v.slot.start + (fade v).riseTicks v.slot (level v)

/-- Apply coverage and timing margins to the part of each playing voice
that reaches its gain threshold. -/
def auditGain : Report C :=
  auditDurations rows (pool.gainDurations bus bookings fade level) (first fade level)
    required lead linger

private theorem order :
    (pool.gainDurations bus bookings fade level).map Prod.fst = requests bus bookings := by
  rw [gainDurations,List.map_map,← pool.durations_order bus bookings]
  rfl

theorem auditGain_iff :
    (auditGain rows pool bus bookings fade level required lead linger).ok ↔
      (∀ v ∈ requests bus bookings, required v → ∀ t, v ∈ pool.playingAt bus bookings t ∧
        level v ≤ (fade v).gain v.slot t →
        ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t) ∧
      ∀ c ∈ rows, ∃ p ∈ pool.gainDurations bus bookings fade level,
        let start := p.1.slot.start + (fade p.1).riseTicks p.1.slot (level p.1)
        p.1.index = c.booking ∧ 0 < p.2 ∧ start ≤ c.slot.start + lead ∧
          c.slot.stop ≤ start + p.2 + linger := by
  rw [← order pool bus bookings fade level]
  exact auditDurations_iff _ _ _ _ _ _
    (fun v t => v ∈ pool.playingAt bus bookings t ∧ level v ≤ (fade v).gain v.slot t)
    (fun m t => pool.gainDurations_iff bus bookings fade level m t)

theorem gainGap_spec {i t : Nat}
    (h : (i,t) ∈ (auditGain rows pool bus bookings fade level required lead linger).gaps) :
    ∃ v ∈ requests bus bookings, v.index = i ∧ required v ∧
      (v ∈ pool.playingAt bus bookings t ∧ level v ≤ (fade v).gain v.slot t) ∧
      (∀ c ∈ rows, c.booking = i → ¬c.slot.active t) ∧
      ∀ u, u < t → v ∈ pool.playingAt bus bookings u ∧ level v ≤ (fade v).gain v.slot u →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u := by
  rw [← order pool bus bookings fade level]
  exact gapDurations_spec _ _ _ _ _ _
    (fun v u => v ∈ pool.playingAt bus bookings u ∧ level v ≤ (fade v).gain v.slot u)
    (fun m u => pool.gainDurations_iff bus bookings fade level m u) h

theorem auditGain_map {D : Type} (f : Caption C → D) :
    let change := fun r : Caption C => (⟨r.booking,f r,r.slot⟩ : Caption D)
    let original := auditGain rows pool bus bookings fade level required lead linger
    auditGain (rows.map change) pool bus bookings fade level required lead linger =
      ⟨original.gaps,original.outside.map change⟩ :=
  auditDurations_map _ _ _ _ _ _ f

/-- Zero threshold preserves the entire original report, including diagnostic order. -/
theorem auditGain_zero :
    auditGain rows pool bus bookings fade (fun _ => 0) required lead linger =
      audit rows pool bus bookings required lead linger := by
  have eq : pool.gainDurations bus bookings fade (fun _ => 0) = pool.durations bus bookings := by
    unfold gainDurations
    conv => rhs; rw [← List.map_id (pool.durations bus bookings)]
    apply List.map_congr_left
    rintro ⟨v,n⟩ m
    simp only [id_eq,(fade v).gainTicks_zero v.slot n (pool.duration_spec bus bookings m).2.1]
  have starts : first fade (fun _ => 0) = fun v => v.slot.start := by
    funext v
    simp [first]
  rw [auditGain,eq,starts,audit]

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

private def assess (ds : List (Voice T × Nat)) : PlaybackReport C :=
  let count := fun (v : Voice T) n => (fade v).gainTicks v.slot (level v) n
  let qualified := ds.map fun (v,n) => (v,count v n)
  let misses := (ds.filter fun (v,n) => count v n < need v).map fun (v,n) =>
    (⟨v.index,n,count v n,need v,count v (v.slot.stop - v.slot.start)⟩ : Shortfall)
  ⟨misses,auditDurations rows qualified (first fade level) required lead linger⟩

/-- Check playback minimums and caption timing against the same voice trace.
The minimum applies independently of the predicate selecting captioned voices. -/
def auditPlayback :=
  assess rows fade level required lead linger need (pool.durations bus bookings)

theorem playbackShortfall_iff (s : Shortfall) :
    s ∈ (auditPlayback rows pool bus bookings fade level required lead linger need).shortfalls ↔
    ∃ v n, (v,n) ∈ pool.durations bus bookings ∧
      (fade v).gainTicks v.slot (level v) n < need v ∧
      s = ⟨v.index,n,(fade v).gainTicks v.slot (level v) n,need v,
        (fade v).gainTicks v.slot (level v) (v.slot.stop - v.slot.start)⟩ := by
  simp [auditPlayback,assess,and_assoc,eq_comm]

theorem auditPlayback_iff :
    (auditPlayback rows pool bus bookings fade level required lead linger need).ok ↔
      pool.Meets bus bookings (gainMinimum fade level need) ∧
        (auditGain rows pool bus bookings fade level required lead linger).ok := by
  rw [meets_gainMinimum_iff]
  simp only [gainDurations,List.forall_mem_map]
  simp [PlaybackReport.ok,auditPlayback,assess,auditGain,gainDurations,List.filter_eq_nil_iff]

/-- Find the least voice limit passing both checks, or none if every limit fails. -/
def minimumVoices (priority : T → Nat) :=
  leastForDurations bus bookings priority fun ds =>
    (assess rows fade level required lead linger need ds).ok

theorem minimumVoices_spec (priority : T → Nat) :
    let passes := fun n => (auditPlayback rows ⟨n,priority⟩ bus bookings fade level
      required lead linger need).ok
    match minimumVoices rows bus bookings fade level required lead linger need priority with
    | none => ∀ k, ¬ passes k
    | some n => passes n ∧ ∀ k, passes k → n ≤ k :=
  leastForDurations_spec bus bookings priority (fun ds =>
    (assess rows fade level required lead linger need ds).ok)

section Mix
variable (volume threshold : Voice T → Rat) (trace : List (Frame T))

private def target (v : Voice T) := Fade.levelFor (volume v) (threshold v)

/-- Check minimum playback and caption timing after per-voice volume and fades.
The volume is constant throughout one booking. -/
def auditMix :=
  assess rows fade (target volume threshold) required lead linger need
    (traceDurations bus bookings trace)

/-- Check all pool sizes for the same volume, fade and caption requirements.
The admission policy and the per-booking inputs stay fixed across sizes. -/
def mixLimits (rule : Allocation T) : Limits :=
  rule.limits bus bookings fun ds =>
    (assess rows fade (target volume threshold) required lead linger need ds).ok

theorem mixLimits_passes (rule : Allocation T) (k : Nat) :
    (mixLimits rows bus bookings fade required lead linger need volume threshold rule).passes k =
      (auditMix rows bus bookings fade required lead linger need volume threshold
        (rule.frames (prepare bus bookings) k)).ok :=
  rule.limits_passes bus bookings
    (fun ds => (assess rows fade (target volume threshold) required lead linger need ds).ok) k

theorem mixShortfall_iff (s : Shortfall) :
    s ∈ (auditMix rows bus bookings fade required lead linger need volume threshold trace).shortfalls ↔
    ∃ v n, (v,n) ∈ traceDurations bus bookings trace ∧
      let count := (fade v).gainTicks v.slot (Fade.levelFor (volume v) (threshold v))
      count n < need v ∧ s = ⟨v.index,n,count n,need v,count (v.slot.stop - v.slot.start)⟩ := by
  simp [auditMix,assess,target,and_assoc]
  grind

variable (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
include path

private theorem interval {v : Voice T} {n : Nat}
    (mem : (v,n) ∈ traceGainDurations bus bookings fade (target volume threshold) trace)
    (tick : Nat) :
    let start := first fade (target volume threshold) v
    start ≤ tick ∧ tick < start + n ↔
      v ∈ snapshot trace tick ∧ threshold v ≤ (fade v).scaledGain v.slot (volume v) tick := by
  rw [← Fade.levelFor_iff]
  exact path.gainDurations_iff bus bookings fade (target volume threshold) mem tick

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
  have timing := auditDurations_iff rows
    (traceGainDurations bus bookings fade (target volume threshold) trace)
    (first fade (target volume threshold)) required lead linger
    (fun v t => v ∈ snapshot trace t ∧ threshold v ≤ (fade v).scaledGain v.slot (volume v) t)
    (fun m t => interval bus bookings fade volume threshold trace path m t)
  rw [traceGainDurations_order] at timing
  change (_ && (auditDurations rows
    (traceGainDurations bus bookings fade (target volume threshold) trace)
    (first fade (target volume threshold)) required lead linger).ok) = true ↔ _
  rw [Bool.and_eq_true,timing]
  simp only [traceGainDurations,List.forall_mem_map]
  simp [auditMix,assess,List.filter_eq_nil_iff,first,target,and_imp]
  grind

theorem mixGap_spec {i t : Nat}
    (h : (i,t) ∈ (auditMix rows bus bookings fade required lead linger need volume threshold trace).timing.gaps) :
    ∃ v ∈ requests bus bookings, v.index = i ∧ required v ∧
      (v ∈ snapshot trace t ∧ threshold v ≤ (fade v).scaledGain v.slot (volume v) t) ∧
      (∀ c ∈ rows, c.booking = i → ¬c.slot.active t) ∧
      ∀ u, u < t → v ∈ snapshot trace u ∧ threshold v ≤ (fade v).scaledGain v.slot (volume v) u →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u := by
  have gap := gapDurations_spec rows (traceGainDurations bus bookings fade (target volume threshold) trace)
    (first fade (target volume threshold)) required lead linger
    (fun v u => v ∈ snapshot trace u ∧ threshold v ≤ (fade v).scaledGain v.slot (volume v) u)
    (fun m u => interval bus bookings fade volume threshold trace path m u) h
  rw [traceGainDurations_order] at gap
  exact gap

end Mix
end Gamelib.Caption
