import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.Hashed
import Gamelib.Presentation.Captions.Basic
import Gamelib.Time.Runs.Difference
import Gamelib.Time.Voices.Trace

/-! Measure missing and extra display time from supplied playback durations. -/

namespace Gamelib.Caption
open VoicePool

variable {T C : Type} (rows : List (Caption C))
variable (ds : List (Voice T × Nat)) (start : Voice T → Nat)
    (required : Voice T → Bool) (lead linger : Nat)

/-- Disjoint intervals for one booking inside a review window. -/
structure TimingRuns where
  missing : List Window
  outside : List Window
  deriving Repr

private def playbackWindows (i : Nat) :=
  ds.filterMap fun (v,n) =>
    if h : v.index = i ∧ required v ∧ 0 < n then
      some (⟨start v - lead,start v + n + linger,by omega⟩ : Window)
    else none

private theorem playbackWindows_iff (i t : Nat) :
    (∃ w ∈ playbackWindows ds start required lead linger i, w.active t) ↔
    ∃ v n, (v,n) ∈ ds ∧ v.index = i ∧ required v ∧ 0 < n ∧
      start v ≤ t + lead ∧ t < start v + n + linger := by
  constructor
  · rintro ⟨w,m,on⟩
    obtain ⟨⟨v,n⟩,mem,eq⟩ := List.mem_filterMap.mp m
    dsimp only at eq
    split at eq
    · rename_i h
      obtain rfl := Option.some.inj eq
      simp [Window.active] at on
      exact ⟨v,n,mem,h.1,h.2.1,h.2.2,by omega⟩
    · contradiction
  · rintro ⟨v,n,mem,idx,req,pos,lo,hi⟩
    refine ⟨⟨start v - lead,start v + n + linger,by omega⟩,?_,by simp [Window.active]; omega⟩
    exact List.mem_filterMap.mpr ⟨(v,n),mem,by simp [idx,req,pos]⟩

/-- Missing time uses required playback. Extra time uses the allowed margins
of all positive durations for this booking, including optional playback. -/
def timingRuns (i : Nat) (review : Window) : TimingRuns :=
  let shown := slots rows i
  let needed := playbackWindows ds start required 0 0 i
  let allowed := playbackWindows ds start (fun _ => true) lead linger i
  ⟨review.subtractRuns needed shown,review.subtractRuns shown allowed⟩

theorem timingRuns_separated (i : Nat) (review : Window) :
    let r := timingRuns rows ds start required lead linger i review
    r.missing.Pairwise (fun a b => a.stop < b.start) ∧
    r.outside.Pairwise (fun a b => a.stop < b.start) :=
  ⟨(review.subtractRuns_spec ..).1,(review.subtractRuns_spec ..).1⟩

theorem missing_iff (i : Nat) (review : Window) (t : Nat) :
    (∃ w ∈ (timingRuns rows ds start required lead linger i review).missing, w.active t) ↔
    review.active t ∧ (∃ v n, (v,n) ∈ ds ∧ v.index = i ∧ required v ∧
      start v ≤ t ∧ t < start v + n) ∧
      ¬∃ c ∈ rows, c.booking = i ∧ c.slot.active t := by
  simp only [timingRuns,(review.subtractRuns_spec _ _).2,active_slots_iff,
    playbackWindows_iff,Nat.add_zero]
  constructor
  · rintro ⟨on,⟨v,n,m,idx,req,_,bounds⟩,miss⟩
    exact ⟨on,⟨v,n,m,idx,req,bounds⟩,miss⟩
  · rintro ⟨on,⟨v,n,m,idx,req,lo,hi⟩,miss⟩
    exact ⟨on,⟨v,n,m,idx,req,by omega,lo,hi⟩,miss⟩

theorem outside_iff (i : Nat) (review : Window) (t : Nat) :
    (∃ w ∈ (timingRuns rows ds start required lead linger i review).outside, w.active t) ↔
    review.active t ∧ (∃ c ∈ rows, c.booking = i ∧ c.slot.active t) ∧
      ¬∃ v n, (v,n) ∈ ds ∧ v.index = i ∧ 0 < n ∧
        start v ≤ t + lead ∧ t < start v + n + linger := by
  simp only [timingRuns,(review.subtractRuns_spec _ _).2,active_slots_iff,
    playbackWindows_iff,true_and]

private def bookingIds :=
  distinctFirst (ds.map (·.1.index) ++ rows.map Caption.booking)

/-- Review each booking once, in duration order followed by caption-only indices. -/
def timingByBooking (review : Window) : List (Nat × TimingRuns) :=
  let captions := groupValuesByKey Caption.booking id rows
  let voices := groupValuesByKey (fun p => p.1.index) id ds
  (bookingIds rows ds).map fun i =>
    (i,timingRuns (captions.getD i []) (voices.getD i []) start required lead linger i review)

private theorem playbackWindows_filter (i : Nat) :
    playbackWindows (ds.filter fun p => p.1.index == i) start required lead linger i =
      playbackWindows ds start required lead linger i := by
  unfold playbackWindows
  rw [List.filterMap_filter]
  congr 1
  funext ⟨v,n⟩
  by_cases h : v.index = i <;> simp [h]

theorem timingByBooking_eq (review : Window) :
    timingByBooking rows ds start required lead linger review =
      (ds.map (·.1.index) ++ rows.map Caption.booking).eraseDups.map fun i =>
        (i,timingRuns rows ds start required lead linger i review) := by
  simp only [timingByBooking,bookingIds,distinctFirst_eq,groupValuesByKey_id,timingRuns,
    playbackWindows_filter,slots,List.filter_filter,Bool.and_self]

/-- The same booking and slot at each row give identical missing and extra runs. -/
theorem timingRuns_eq_of_timing_eq {D : Type} {other : List (Caption D)}
    (same : rows.map timing = other.map timing) (i : Nat) (review : Window) :
    timingRuns rows ds start required lead linger i review =
      timingRuns other ds start required lead linger i review := by
  simp only [timingRuns,slots_eq_of_timing_eq same]

/-- Preserve the entire ordered report, including caption-only bookings. -/
theorem timingByBooking_eq_of_timing_eq {D : Type} {other : List (Caption D)}
    (same : rows.map timing = other.map timing) (review : Window) :
    timingByBooking rows ds start required lead linger review =
      timingByBooking other ds start required lead linger review := by
  have ids : rows.map booking = other.map booking := by
    simpa [timing,Function.comp_def] using congrArg (List.map Prod.fst) same
  simp only [timingByBooking_eq,ids,timingRuns_eq_of_timing_eq rows ds start required lead linger same]

theorem timingByBooking_nodup (review : Window) :
    ((timingByBooking rows ds start required lead linger review).map Prod.fst).Nodup := by
  simp [timingByBooking_eq,Function.comp_def,eraseDups_nodup]

/-- Merge each diagnostic across bookings, counting overlapping ticks once per category. -/
def TimingRuns.merge (reports : List (Nat × TimingRuns)) : TimingRuns :=
  ⟨Window.runs (reports.flatMap (·.2.missing)),Window.runs (reports.flatMap (·.2.outside))⟩

theorem TimingRuns.merge_separated (reports : List (Nat × TimingRuns)) :
    (merge reports).missing.Pairwise (fun a b => a.stop < b.start) ∧
    (merge reports).outside.Pairwise (fun a b => a.stop < b.start) :=
  ⟨(Window.runs_spec _).1,(Window.runs_spec _).1⟩

theorem merged_missing_iff (review : Window) (t : Nat) :
    (∃ w ∈ (TimingRuns.merge (timingByBooking rows ds start required lead linger review)).missing,
      w.active t) ↔
      ∃ i, ∃ w ∈ (timingRuns rows ds start required lead linger i review).missing, w.active t := by
  rw [TimingRuns.merge,timingByBooking_eq]
  simp only [(Window.runs_spec _).2,List.mem_flatMap,List.mem_map,List.mem_eraseDups,
    List.mem_append]
  constructor
  · rintro ⟨w,⟨_,⟨i,_,rfl⟩,m⟩,on⟩
    exact ⟨i,w,m,on⟩
  · rintro ⟨i,w,m,on⟩
    obtain ⟨_,⟨v,n,mem,eq,_⟩,_⟩ :=
      (missing_iff rows ds start required lead linger i review t).mp ⟨w,m,on⟩
    exact ⟨w,⟨_,⟨i,.inl ⟨(v,n),mem,eq⟩,rfl⟩,m⟩,on⟩

theorem merged_outside_iff (review : Window) (t : Nat) :
    (∃ w ∈ (TimingRuns.merge (timingByBooking rows ds start required lead linger review)).outside,
      w.active t) ↔
      ∃ i, ∃ w ∈ (timingRuns rows ds start required lead linger i review).outside, w.active t := by
  rw [TimingRuns.merge,timingByBooking_eq]
  simp only [(Window.runs_spec _).2,List.mem_flatMap,List.mem_map,List.mem_eraseDups,
    List.mem_append]
  constructor
  · rintro ⟨w,⟨_,⟨i,_,rfl⟩,m⟩,on⟩
    exact ⟨i,w,m,on⟩
  · rintro ⟨i,w,m,on⟩
    obtain ⟨_,⟨c,mem,eq,_⟩,_⟩ :=
      (outside_iff rows ds start required lead linger i review t).mp ⟨w,m,on⟩
    exact ⟨w,⟨_,⟨i,.inr ⟨c,mem,eq⟩,rfl⟩,m⟩,on⟩

end Gamelib.Caption
