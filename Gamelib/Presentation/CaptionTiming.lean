import Gamelib.Presentation.CaptionTiming.Window
import Gamelib.Presentation.Captions.Basic
import Gamelib.Presentation.CaptionGain.Audit
import Gamelib.Time.Fade.Voices

/-! Generate caption windows from a completed trace or the standard voice pool. -/

namespace Gamelib.Caption
open VoicePool

variable {I T C : Type} [DecidableEq I] (pool : VoicePool T) (bus : I)
  (bookings : List (Booking I T)) (text : Voice T → Option C) (ticks : C → Nat)
  (fade : Voice T → Fade) (level : Voice T → Rat) (lead linger : Nat)

private def rowFor (v : Voice T) (n : Nat) : Option (Caption C) :=
  if h : 0 < n then
    let start := gainStart fade level v
    let w : Window := ⟨start,start+n,by omega⟩
    (text v).map fun c => ⟨v.index,c,readingWindow w lead linger (ticks c)⟩
  else none

section Trace
variable (trace : List (Frame T))

/-- Generate rows in booking order from the supplied voice allocation.
Skip occurrences with no text or no qualifying playback ticks. -/
def timeTrace :=
  (traceGainDurations bus bookings fade level trace).filterMap fun (v,n) =>
    rowFor text ticks fade level lead linger v n

theorem mem_timeTrace {row : Caption C} :
    row ∈ timeTrace bus bookings text ticks fade level lead linger trace ↔
      ∃ v n, (v,n) ∈ traceGainDurations bus bookings fade level trace ∧
        ∃ h : 0 < n, text v = some row.content ∧ row.booking = v.index ∧
          let start := gainStart fade level v
          row.slot = readingWindow ⟨start,start+n,by omega⟩ lead linger (ticks row.content) := by
  rw [timeTrace,List.mem_filterMap]
  constructor
  · rintro ⟨⟨v,n⟩,mem,eq⟩
    change rowFor text ticks fade level lead linger v n = some row at eq
    unfold rowFor at eq
    split at eq
    · rename_i pos
      obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨v,n,mem,pos,hc,rfl,rfl⟩
    · contradiction
  · rintro ⟨v,n,mem,pos,hc,same,slot⟩
    refine ⟨(v,n),mem,?_⟩
    change rowFor text ticks fade level lead linger v n = some row
    rw [rowFor,dite_eq_left pos]
    dsimp only
    rw [hc,Option.map_some]
    exact congrArg some (by cases row; simp_all)

theorem timeTrace_audit
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace) :
    (auditGainTrace (timeTrace bus bookings text ticks fade level lead linger trace)
      bus bookings fade level (fun v => (text v).isSome) lead linger trace).ok := by
  apply (auditGainTrace_iff _ _ _ _ _ _ _ _ _ path).mpr
  constructor
  · intro v m selected t playing
    rw [← traceDurations_order bus bookings trace] at m
    obtain ⟨⟨v,n⟩,mem,rfl⟩ := List.mem_map.mp m
    let k := (fade v).gainTicks v.slot (level v) n
    have heard : (v,k) ∈ traceGainDurations bus bookings fade level trace :=
      List.mem_map_of_mem mem
    obtain ⟨lo,hi⟩ := (path.gainDurations_iff bus bookings fade level heard t).mpr playing
    have pos : 0 < k := by omega
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp selected
    let start := gainStart fade level v
    let w : Window := ⟨start,start+k,by omega⟩
    let slot := readingWindow w lead linger (ticks c)
    refine ⟨⟨v.index,c,slot⟩,List.mem_filterMap.mpr ⟨(v,k),heard,?_⟩,rfl,?_⟩
    · simp [rowFor,pos,hc,slot,w,start]
    · have ok : Within w lead linger slot := readingWindow_within ..
      simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨Nat.le_trans ok.1 lo,Nat.lt_of_lt_of_le hi ok.2.1⟩
  · intro row m
    obtain ⟨v,n,mem,pos,_,same,slot⟩ := (mem_timeTrace ..).mp m
    let start := gainStart fade level v
    let w : Window := ⟨start,start+n,by omega⟩
    refine ⟨(v,n),mem,same.symm,pos,?_⟩
    dsimp only
    rw [slot]
    exact (readingWindow_within w lead linger (ticks row.content)).2.2

end Trace

/-- Generate one caption per selected occurrence reaching the gain threshold.
Rows follow booking order. Check readingShortfalls for unmet reading times. -/
def timeRows :=
  timeTrace bus bookings text ticks fade level lead linger (pool.frames bus bookings)

theorem timeTrace_frames :
    timeTrace bus bookings text ticks fade level lead linger (pool.frames bus bookings) =
      timeRows pool bus bookings text ticks fade level lead linger := rfl

theorem mem_timeRows {row : Caption C} :
    row ∈ timeRows pool bus bookings text ticks fade level lead linger ↔
      ∃ v n, (v,n) ∈ pool.gainDurations bus bookings fade level ∧
        ∃ h : 0 < n, text v = some row.content ∧ row.booking = v.index ∧
          let start := v.slot.start + (fade v).riseTicks v.slot (level v)
          row.slot = readingWindow ⟨start,start+n,by omega⟩ lead linger (ticks row.content) := by
  exact mem_timeTrace bus bookings text ticks fade level lead linger (pool.frames bus bookings)

theorem timeRows_audit :
    (auditGain (timeRows pool bus bookings text ticks fade level lead linger)
      pool bus bookings fade level (fun v => (text v).isSome) lead linger).ok := by
  exact timeTrace_audit bus bookings text ticks fade level lead linger _
    (pool.follows_frames bus bookings)

end Gamelib.Caption
