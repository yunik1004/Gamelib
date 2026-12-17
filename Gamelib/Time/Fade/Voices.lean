import Gamelib.Time.Fade.Samples
import Gamelib.Time.Fade.Thresholds
import Gamelib.Time.Voices.Measurement

/-! Measure fade levels and threshold durations on surviving voices. -/

namespace Gamelib

namespace VoicePool

variable {T I : Type} [DecidableEq I] (pool : VoicePool T) (bus : I)
  (bookings : List (Booking I T)) (fade : Voice T → Fade) (level : Voice T → Rat)

/-- Left endpoint for the interval measured by gainDurations or traceGainDurations.
A zero duration means no tick qualifies, even if this endpoint lies inside the slot. -/
def gainStart (v : Voice T) :=
  v.slot.start + (fade v).riseTicks v.slot (level v)

/-- Count qualifying ticks for each original booking in an existing frame trace. -/
def traceGainDurations (trace : List (Frame T)) :=
  (traceDurations bus bookings trace).map fun (v,n) => (v,(fade v).gainTicks v.slot (level v) n)

theorem traceGainDurations_order (trace : List (Frame T)) :
    (traceGainDurations bus bookings fade level trace).map Prod.fst = requests bus bookings := by
  rw [traceGainDurations,List.map_map,← traceDurations_order bus bookings trace]
  rfl

theorem Follows.gainDurations_iff {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
    {v : Voice T} {n : Nat}
    (mem : (v,n) ∈ traceGainDurations bus bookings fade level trace) (tick : Nat) :
    let first := v.slot.start + (fade v).riseTicks v.slot (level v)
    first ≤ tick ∧ tick < first + n ↔
      v ∈ snapshot trace tick ∧ level v ≤ (fade v).gain v.slot tick := by
  obtain ⟨⟨w,k⟩,played,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ((fade w).gainTicks_iff w.slot (level w) k tick).trans ?_
  rw [path.duration_iff bus bookings played]
  have bound := (traceDuration_spec bus bookings trace (fun f h u lost =>
    path.source (by simp) f h u (List.mem_append_right _ lost)) played).2.1
  have ordered := w.slot.ordered
  simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
  grind

/-- Count ticks that reached the chosen gain before rejection, interruption or completion. -/
def gainDurations :=
  (pool.durations bus bookings).map fun (v,n) => (v,(fade v).gainTicks v.slot (level v) n)

theorem gainDurations_iff {v : Voice T} {n : Nat}
    (mem : (v,n) ∈ pool.gainDurations bus bookings fade level) (tick : Nat) :
    let first := v.slot.start + (fade v).riseTicks v.slot (level v)
    first ≤ tick ∧ tick < first + n ↔
      v ∈ pool.playingAt bus bookings tick ∧ level v ≤ (fade v).gain v.slot tick :=
  (pool.follows_frames bus bookings).gainDurations_iff bus bookings fade level mem tick

/-- A per-occurrence minimum suitable for minimumFor and Scenario.minimum. -/
def gainMinimum (need : Voice T → Nat) (v : Voice T) :=
  (fade v).requiredTicks v.slot (level v) (need v)

theorem meets_gainMinimum_iff (need : Voice T → Nat) :
    pool.Meets bus bookings (gainMinimum fade level need) ↔
      ∀ entry ∈ pool.gainDurations bus bookings fade level, need entry.1 ≤ entry.2 := by
  rw [← shortfalls_empty_iff,shortfalls,List.filter_eq_nil_iff,gainDurations,List.forall_mem_map]
  apply forall_congr'
  rintro ⟨v,n⟩
  apply forall_congr'
  intro m
  have bound := (pool.duration_spec bus bookings m).2.1
  have eq : gainMinimum fade level need v ≤ n ↔ need v ≤ (fade v).gainTicks v.slot (level v) n :=
    (fade v).requiredTicks_iff v.slot (level v) (need v) n bound
  simpa using eq

end VoicePool

end Gamelib
