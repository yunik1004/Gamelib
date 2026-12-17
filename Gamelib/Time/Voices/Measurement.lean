import Std.Data.TreeMap
import Gamelib.Time.Voices.Scheduling

/-! Measure continuous playback from admission to interruption or scheduled stop. -/

namespace Gamelib.VoicePool

variable {I T : Type}
variable (pool : VoicePool T)
variable [DecidableEq I] (bus : I) (bookings : List (Booking I T))

-- Index cuts by the original booking occurrence. A rejected voice ends at its start.
private def cuts (trace : List (Frame T)) : Std.TreeMap Nat Nat :=
  trace.foldr (fun f later => f.lost.foldl (fun m v => m.insert v.index f.tick) later) ∅

private theorem lookup_cuts (trace : List (Frame T)) (i : Nat) :
    (cuts trace)[i]? =
      (trace.find? (fun f => f.lost.any (fun v => v.index == i))).map Frame.tick := by
  have batch (vs : List (Voice T)) (t : Nat) (m : Std.TreeMap Nat Nat) :
      (vs.foldl (fun acc v => acc.insert v.index t) m)[i]? =
        if vs.any (fun v => v.index == i) then some t else m[i]? := by
    induction vs generalizing m with
    | nil => rfl
    | cons v vs ih =>
      rw [List.foldl_cons,ih,Std.TreeMap.getElem?_insert]
      simp only [List.any_cons,Bool.or_eq_true,beq_iff_eq,Nat.compare_eq_eq]
      grind
  induction trace with
  | nil => rfl
  | cons f fs ih =>
    unfold cuts at ih ⊢
    rw [List.foldr_cons,batch,List.find?_cons]
    cases h : f.lost.any (fun v => v.index == i) <;> simp [ih]

private def playedDurations (vs : List (Voice T)) (trace : List (Frame T)) :=
  let ends := cuts trace
  vs.map fun v => (v,(ends[v.index]?).getD v.slot.stop - v.slot.start)

/-- Durations in booking order on the selected bus. Zero means the voice was rejected. -/
def durations : List (Voice T × Nat) :=
  playedDurations (requests bus bookings) (pool.frames bus bookings)

/-- Cache booking order and start batches for duration queries across pools. -/
def prepareDurations : VoicePool T → List (Voice T × Nat) :=
  let vs := requests bus bookings
  let schedule := prepareRequests vs
  fun candidate => playedDurations vs (schedule.frames candidate)

theorem prepareDurations_eq :
    prepareDurations bus bookings pool = pool.durations bus bookings := rfl

private theorem index_unique {v w : Voice T} (a : v ∈ requests bus bookings)
    (b : w ∈ requests bus bookings) (same : v.index = w.index) : v = w := by
  obtain ⟨⟨x,i⟩,m,rfl⟩ := List.mem_map.mp a
  obtain ⟨⟨y,j⟩,n,rfl⟩ := List.mem_map.mp b
  change i = j at same
  subst j
  have hx := (List.mem_zipIdx (List.mem_filter.mp m).1).2.2
  have hy := (List.mem_zipIdx (List.mem_filter.mp n).1).2.2
  rw [hx,hy]

/-- Match losses to original booking indices, falling back to the scheduled stop. -/
def traceDurations (trace : List (Frame T)) :=
  playedDurations (requests bus bookings) trace

private theorem sameCuts {reference trace : List (Frame T)}
    (same : SameAllocation reference trace) (i : Nat) :
    (cuts reference)[i]? = (cuts trace)[i]? := by
  rw [lookup_cuts,lookup_cuts]
  induction reference generalizing trace with
  | nil =>
    cases trace with
    | nil => rfl
    | cons => contradiction
  | cons e es ih =>
    cases trace with
    | nil => contradiction
    | cons f fs =>
      obtain ⟨tick,_,lost,next⟩ := same
      rw [List.find?_cons,List.find?_cons,lost.any_eq]
      split
      · exact congrArg some tick
      · exact ih next

/-- Matching allocation decisions preserve every duration in booking order. -/
theorem SameAllocation.traceDurations_eq {reference trace : List (Frame T)}
    (same : SameAllocation reference trace) :
    traceDurations bus bookings reference = traceDurations bus bookings trace := by
  unfold traceDurations playedDurations
  simp only [sameCuts same]

theorem traceDurations_order (trace : List (Frame T)) :
    (traceDurations bus bookings trace).map Prod.fst = requests bus bookings := by
  simp [traceDurations,playedDurations,List.map_map,Function.comp_def]

section Trace
variable (trace : List (Frame T))
  (valid : ∀ f ∈ trace, ∀ v ∈ f.lost, v ∈ requests bus bookings ∧ v.slot.active f.tick)
include valid

private theorem cut_iff (v : Voice T) (m : v ∈ requests bus bookings) (f : Frame T)
    (h : f ∈ trace) :
    f.lost.any (fun w => w.index == v.index) ↔ v ∈ f.lost := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w,mem,eq⟩
    have src := valid f h w mem
    exact (index_unique bus bookings src.1 m (beq_iff_eq.mp eq)) ▸ mem
  · exact fun lost => ⟨v,lost,by simp⟩

/-- A duration ends at the scheduled stop or at the first frame that drops the voice. -/
theorem traceDuration_spec {v : Voice T} {n : Nat} (m : (v,n) ∈ traceDurations bus bookings trace) :
    v ∈ requests bus bookings ∧ n ≤ v.slot.stop - v.slot.start ∧
    ((n = v.slot.stop - v.slot.start ∧ ∀ f ∈ trace, v ∉ f.lost) ∨
      ∃ f ∈ trace, v ∈ f.lost ∧ f.tick = v.slot.start + n ∧ f.tick < v.slot.stop) := by
  obtain ⟨w,mem,eq⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rw [lookup_cuts]
  refine ⟨mem,?_⟩
  cases h : trace.find? (fun f => f.lost.any (fun v => v.index == w.index)) with
  | none =>
    refine ⟨Nat.le_refl _,.inl ⟨rfl,?_⟩⟩
    intro f seen lost
    exact List.find?_eq_none.mp h f seen ((cut_iff bus bookings trace valid w mem f seen).mpr lost)
  | some f =>
    have seen := List.mem_of_find?_eq_some h
    have found := List.find?_some h
    have lost := (cut_iff bus bookings trace valid w mem f seen).mp found
    have live := (valid f seen w lost).2
    simp [Window.active] at live
    simp only [Option.map_some,Option.getD_some]
    exact ⟨by omega,.inr ⟨f,seen,lost,by omega,live.2⟩⟩

end Trace

/-- A duration ends at the scheduled stop or at the unique frame that drops the voice. -/
theorem duration_spec {v : Voice T} {n : Nat} (m : (v,n) ∈ pool.durations bus bookings) :
    v ∈ requests bus bookings ∧ n ≤ v.slot.stop - v.slot.start ∧
    ((n = v.slot.stop - v.slot.start ∧ ∀ f ∈ pool.frames bus bookings, v ∉ f.lost) ∨
      ∃ f ∈ pool.frames bus bookings, v ∈ f.lost ∧ f.tick = v.slot.start + n ∧ f.tick < v.slot.stop) :=
  traceDuration_spec bus bookings _ (fun f h w lost =>
    (pool.frames_valid bus bookings f h).2.2.2.1 w (List.mem_append_right _ lost)) m

section PlaybackTrace
variable {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
include path

/-- Each reported duration describes the exact half-open playback interval. -/
theorem Follows.duration_iff
    {v : Voice T} {n : Nat} (m : (v,n) ∈ traceDurations bus bookings trace)
    (tick : Nat) :
    v ∈ snapshot trace tick ↔ v.slot.start ≤ tick ∧ tick < v.slot.start + n := by
  obtain ⟨mem,_,outcome⟩ := traceDuration_spec bus bookings trace
    (fun f h w lost => path.source (by simp) f h w (List.mem_append_right _ lost)) m
  rw [path.snapshot_iff bus bookings v mem]
  simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
  rcases outcome with ⟨rfl,full⟩ | ⟨f,seen,lost,stop,bound⟩
  · have := v.slot.ordered
    exact ⟨fun h => by omega,fun h => ⟨by omega,fun g mg _ => full g mg⟩⟩
  · constructor
    · rintro ⟨live,safe⟩
      have : ¬f.tick ≤ tick := fun le => safe f seen le lost
      omega
    · intro live
      refine ⟨by omega,?_⟩
      intro g mg le gone
      let r := fun a b : Frame T => v ∈ a.lost → v ∈ b.lost → a.tick = b.tick
      have order := (path.distinct (requests_nodup bus bookings) (by simp) (by simp) (times_sorted _)).2
      have fw : trace.Pairwise r := order.imp fun h x y =>
        False.elim (h.2 v x (List.mem_append_right _ y))
      have bw : trace.Pairwise (flip r) := order.imp fun h y x =>
        False.elim (h.2 v x (List.mem_append_right _ y))
      have eq := List.Pairwise.forall_of_forall_of_flip (fun _ _ _ _ => rfl)
        fw bw seen mg lost gone
      omega

end PlaybackTrace

theorem playingAt_iff (v : Voice T) (m : v ∈ requests bus bookings) (tick : Nat) :
    v ∈ pool.playingAt bus bookings tick ↔ v.slot.active tick ∧
      ∀ f ∈ pool.frames bus bookings, f.tick ≤ tick → v ∉ f.lost :=
  (pool.follows_frames bus bookings).snapshot_iff bus bookings v m tick

/-- Each reported duration describes the exact half-open playback interval. -/
theorem duration_iff {v : Voice T} {n : Nat} (m : (v,n) ∈ pool.durations bus bookings)
    (tick : Nat) :
    v ∈ pool.playingAt bus bookings tick ↔ v.slot.start ≤ tick ∧ tick < v.slot.start + n :=
  (pool.follows_frames bus bookings).duration_iff bus bookings m tick

theorem durations_order :
    (pool.durations bus bookings).map Prod.fst = requests bus bookings := by
  simp [durations,playedDurations,List.map_map,Function.comp_def]

theorem traceDurations_full {trace : List (Frame T)} (clean : ∀ f ∈ trace, f.lost = []) :
    traceDurations bus bookings trace =
      (requests bus bookings).map fun v => (v,v.slot.stop - v.slot.start) := by
  unfold traceDurations playedDurations
  apply List.map_congr_left
  intro v _
  have miss : trace.find? (fun f => f.lost.any (fun w => w.index == v.index)) = none :=
    List.find?_eq_none.mpr fun f mem => by simp [clean f mem]
  simp [lookup_cuts,miss]

variable (need : Voice T → Nat)

/-- Each booking plays continuously from its start for the requested number of ticks. -/
def Meets : Prop :=
  ∀ v ∈ requests bus bookings, ∀ tick, v.slot.start ≤ tick → tick < v.slot.start + need v →
    v ∈ pool.playingAt bus bookings tick

/-- Return the occurrences that fell short, paired with their actual durations. -/
def shortfalls :=
  (pool.durations bus bookings).filter fun (v,n) => n < need v

theorem Follows.shortfalls_empty_iff {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace) :
    ((traceDurations bus bookings trace).filter fun (v,n) => n < need v) = [] ↔
      ∀ v ∈ requests bus bookings, ∀ t, v.slot.start ≤ t → t < v.slot.start + need v →
        v ∈ snapshot trace t := by
  rw [List.filter_eq_nil_iff]
  constructor
  · intro ok v m t lo hi
    rw [← traceDurations_order bus bookings trace] at m
    obtain ⟨⟨w,n⟩,seen,eq⟩ := List.mem_map.mp m
    change w = v at eq
    subst w
    have bound := ok _ seen
    simp at bound
    exact (path.duration_iff bus bookings seen t).mpr ⟨lo,by omega⟩
  · rintro ok ⟨v,n⟩ m
    simp
    have src : v ∈ requests bus bookings := by
      rw [← traceDurations_order bus bookings trace]
      exact List.mem_map.mpr ⟨_,m,rfl⟩
    apply Nat.le_of_not_gt
    intro tooShort
    have heard := ok v src (v.slot.start+n) (by omega) (by omega)
    have := (path.duration_iff bus bookings m _).mp heard
    omega

theorem shortfalls_empty_iff : pool.shortfalls bus bookings need = [] ↔
    pool.Meets bus bookings need :=
  (pool.follows_frames bus bookings).shortfalls_empty_iff bus bookings need

end Gamelib.VoicePool
