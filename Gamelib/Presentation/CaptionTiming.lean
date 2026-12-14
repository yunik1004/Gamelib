import Gamelib.Presentation.CaptionGain

namespace Gamelib.Caption
open VoicePool

/-- Extend the end first, then move the start earlier. Never cross tick zero.
If reading time does not fit, use the entire permitted interval. -/
def readingWindow (w : Window) (lead linger reading : Nat) : Window :=
  let extra := reading - (w.stop - w.start)
  ⟨w.start - min lead (extra - linger),w.stop + min linger extra,by
    have := w.ordered
    omega⟩

def Within (w : Window) (lead linger : Nat) (out : Window) : Prop :=
  out.start ≤ w.start ∧ w.stop ≤ out.stop ∧
    w.start ≤ out.start + lead ∧ out.stop ≤ w.stop + linger

theorem readingWindow_within (w : Window) (lead linger reading : Nat) :
    Within w lead linger (readingWindow w lead linger reading) := by
  unfold Within readingWindow
  dsimp only
  omega

theorem readingWindow_deficit (w : Window) (lead linger reading : Nat) :
    let out := readingWindow w lead linger reading
    reading - (out.stop - out.start) = reading - (w.stop + linger - (w.start - lead)) := by
  have := w.ordered
  dsimp only [readingWindow]
  omega

/-- Minimize the reading deficit, then display duration, then early display. -/
theorem readingWindow_best (w : Window) (lead linger reading : Nat) {other : Window}
    (ok : Within w lead linger other) :
    let out := readingWindow w lead linger reading
    let span := fun r : Window => r.stop - r.start
    reading - span out ≤ reading - span other ∧
      (reading - span out = reading - span other → span out ≤ span other) ∧
      (span out = span other → other.start ≤ out.start) := by
  have := w.ordered
  unfold Within at ok
  dsimp only [readingWindow]
  omega

variable {I T C : Type} [DecidableEq I] (pool : VoicePool T) (bus : I)
  (bookings : List (Booking I T)) (text : Voice T → Option C) (ticks : C → Nat)
  (fade : Voice T → Fade) (level : Voice T → Rat) (lead linger : Nat)

private def rowFor (v : Voice T) (n : Nat) : Option (Caption C) :=
  if h : 0 < n then
    let start := v.slot.start + (fade v).riseTicks v.slot (level v)
    let w : Window := ⟨start,start+n,by omega⟩
    (text v).map fun c => ⟨v.index,c,readingWindow w lead linger (ticks c)⟩
  else none

/-- Generate one caption per selected occurrence reaching the gain threshold.
Rows follow booking order. Check readingShortfalls for unmet reading times. -/
def timeRows :=
  (pool.gainDurations bus bookings fade level).filterMap fun (v,n) =>
    rowFor text ticks fade level lead linger v n

/-- Return each short row and the number of extra ticks it needs. -/
def readingShortfalls (rows : List (Caption C)) : List (Caption C × Nat) :=
  rows.filterMap fun r =>
    let deficit := ticks r.content - (r.slot.stop - r.slot.start)
    if 0 < deficit then some (r,deficit) else none

theorem mem_readingShortfalls {rows : List (Caption C)} {r : Caption C} {n : Nat} :
    (r,n) ∈ readingShortfalls ticks rows ↔
      r ∈ rows ∧ 0 < n ∧ n = ticks r.content - (r.slot.stop - r.slot.start) := by
  simp only [readingShortfalls,List.mem_filterMap]
  constructor
  · rintro ⟨x,m,h⟩
    split at h <;> cases h
    exact ⟨m,by assumption,rfl⟩
  · rintro ⟨m,pos,rfl⟩
    exact ⟨r,m,ite_eq_left pos⟩

theorem mem_timeRows {row : Caption C} :
    row ∈ timeRows pool bus bookings text ticks fade level lead linger ↔
      ∃ v n, (v,n) ∈ pool.gainDurations bus bookings fade level ∧
        ∃ h : 0 < n, text v = some row.content ∧ row.booking = v.index ∧
          let start := v.slot.start + (fade v).riseTicks v.slot (level v)
          row.slot = readingWindow ⟨start,start+n,by omega⟩ lead linger (ticks row.content) := by
  rw [timeRows,List.mem_filterMap]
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

theorem timeRows_audit :
    (auditGain (timeRows pool bus bookings text ticks fade level lead linger)
      pool bus bookings fade level (fun v => (text v).isSome) lead linger).ok := by
  rw [auditGain_iff]
  constructor
  · intro v m selected t playing
    rw [← pool.durations_order bus bookings] at m
    obtain ⟨⟨v,n⟩,mem,rfl⟩ := List.mem_map.mp m
    let k := (fade v).gainTicks v.slot (level v) n
    have heard : (v,k) ∈ pool.gainDurations bus bookings fade level :=
      List.mem_map_of_mem mem
    obtain ⟨lo,hi⟩ := (pool.gainDurations_iff bus bookings fade level heard t).mpr playing
    have pos : 0 < k := by omega
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp selected
    let start := v.slot.start + (fade v).riseTicks v.slot (level v)
    let w : Window := ⟨start,start+k,by omega⟩
    let slot := readingWindow w lead linger (ticks c)
    refine ⟨⟨v.index,c,slot⟩,List.mem_filterMap.mpr ⟨(v,k),heard,?_⟩,rfl,?_⟩
    · simp [rowFor,pos,hc,slot,w,start]
    · have ok : Within w lead linger slot := readingWindow_within ..
      simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨Nat.le_trans ok.1 lo,Nat.lt_of_lt_of_le hi ok.2.1⟩
  · intro row m
    obtain ⟨v,n,mem,pos,_,same,slot⟩ := (mem_timeRows ..).mp m
    let start := v.slot.start + (fade v).riseTicks v.slot (level v)
    let w : Window := ⟨start,start+n,by omega⟩
    refine ⟨(v,n),mem,same.symm,pos,?_⟩
    dsimp only
    rw [slot]
    exact (readingWindow_within w lead linger (ticks row.content)).2.2

end Gamelib.Caption
