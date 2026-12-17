import Gamelib.Time.CycleIndices
import Gamelib.Time.CycleIntersection
import Gamelib.Time.TrackPeak.Copies

namespace Gamelib.Cadence

/-- A set of repeating clips with a common multiple of their periods.
Use Mix.onBus to select tracks and compute the least common multiple. -/
structure Mix (K : Type) where
  keys : List K
  cycle : K → Cycle
  duration : K → Nat
  period : Nat
  positive : 0 < period
  divides : ∀ k ∈ keys, (cycle k).period ∣ period

namespace Mix
variable {K I : Type}

private def span (cycle : K → Cycle) : List K → Nat
  | [] => 1
  | k :: ks => (cycle k).period.lcm (span cycle ks)

private def spanTR (cycle : K → Cycle) (ks : List K) :=
  ks.foldl (fun n k => n.lcm (cycle k).period) 1

@[csimp] private theorem span_eq : @span = @spanTR := by
  funext K cycle ks
  have loop (acc : Nat) :
      ks.foldl (fun n k => n.lcm (cycle k).period) acc = acc.lcm (span cycle ks) := by
    induction ks generalizing acc with
    | nil => simp [span]
    | cons k ks ih => rw [List.foldl_cons, ih, Nat.lcm_assoc, span]
  simpa [spanTR] using (loop 1).symm

private theorem span_spec (cycle : K → Cycle) (ks : List K) :
    0 < span cycle ks ∧ ∀ k ∈ ks, (cycle k).period ∣ span cycle ks := by
  induction ks with
  | nil => simp [span]
  | cons k ks ih =>
    rw [span,List.forall_mem_cons]
    exact ⟨Nat.lcm_pos (cycle k).positive ih.1,Nat.dvd_lcm_left ..,
      fun i m => Nat.dvd_trans (ih.2 i m) (Nat.dvd_lcm_right ..)⟩

/-- Count each key once. Omit zero-length clips and other buses before
computing the common period. -/
def onBus [DecidableEq K] [DecidableEq I] (keys : List K) (cycle : K → Cycle)
    (bus : K → I) (duration : K → Nat) (owner : I) : Mix K :=
  let ks := keys.eraseDups.filter fun k => bus k == owner && 0 < duration k
  ⟨ks,cycle,duration,span cycle ks,(span_spec cycle ks).1,(span_spec cycle ks).2⟩

variable (mix : Mix K)

/-- Number of starts in one common period, before combining simultaneous
events. This estimate needs one division per track. -/
def startCount := (mix.keys.map fun k => mix.period / (mix.cycle k).period).sum

/-- Count all occurrences active at t, including overlapping repeats. -/
def demand (t : Nat) : Nat :=
  (mix.keys.map fun k => (mix.cycle k).activeCopies (mix.duration k) t).sum

/-- Sum of the separate track peaks. It can exceed the actual peak. -/
def upperBound :=
  (mix.keys.map fun k => (mix.cycle k).peakCopies (mix.duration k)).sum

-- Accumulate each per-track quantity without constructing an intermediate list.
@[inline] private def sumTracks (value : K → Nat) : Nat :=
  mix.keys.foldl (fun total k => total + value k) 0

private theorem sumTracks_eq (value : K → Nat) :
    (mix.keys.map value).sum = mix.sumTracks value := by
  rw [List.sum_eq_foldl, List.foldl_map]
  rfl

private def startCountTR := mix.sumTracks fun k => mix.period / (mix.cycle k).period

@[csimp] private theorem startCount_eq : @startCount = @startCountTR := by
  funext K mix
  exact mix.sumTracks_eq _

private def demandTR (t : Nat) :=
  mix.sumTracks fun k => (mix.cycle k).activeCopies (mix.duration k) t

@[csimp] private theorem demand_eq : @demand = @demandTR := by
  funext K mix t
  exact mix.sumTracks_eq _

private def upperBoundTR := mix.sumTracks fun k => (mix.cycle k).peakCopies (mix.duration k)

@[csimp] private theorem upperBound_eq : @upperBound = @upperBoundTR := by
  funext K mix
  exact mix.sumTracks_eq _

theorem upperBound_spec (t : Nat) :
    mix.demand t ≤ mix.upperBound ∧
    (mix.demand t = mix.upperBound ↔ ∀ k ∈ mix.keys,
      (mix.cycle k).activeCopies (mix.duration k) t = (mix.cycle k).peakCopies (mix.duration k)) := by
  unfold demand upperBound
  generalize mix.keys = ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons,← ih.2]
    have := (mix.cycle k).activeCopies_le_peakCopies (mix.duration k) t
    omega

/-- Common start ticks after all tracks have reached their maximum overlap.
Long clips can also reach the combined peak between starts. -/
def alignedStarts :=
  Cycle.common (mix.keys.map fun k => (mix.cycle k).peakStarts (mix.duration k))

theorem aligned_peak {c : Cycle} (hit : c ∈ mix.alignedStarts) :
    mix.demand c.first = mix.upperBound := by
  have all := (Cycle.common_spec _ c.first).mp ⟨c,hit,Nat.le_refl _,by simp⟩
  exact (mix.upperBound_spec c.first).2.mpr fun k mem =>
    (mix.cycle k).activeCopies_eq_peakCopies_of_occurs (all _ (List.mem_map_of_mem mem))

/-- Periodic windows in which each track separately reaches its peak. -/
def peakPulses := mix.keys.map fun k => (mix.cycle k).peakPulse (mix.duration k)

theorem peakPulses_iff (t : Nat) :
    (∀ p ∈ mix.peakPulses, p.Active t) ↔ mix.upperBound ≤ mix.demand t := by
  simp only [peakPulses,List.forall_mem_map,← Cycle.activeCopies_eq_peakCopies_iff,← (mix.upperBound_spec t).2]
  have := (mix.upperBound_spec t).1
  omega

section Bus
variable [DecidableEq K] [DecidableEq I] (keys : List K) (cycle : K → Cycle)
  (bus : K → I) (duration : K → Nat) (owner : I)

theorem onBus_demand (t : Nat) :
    (onBus keys cycle bus duration owner).demand t =
      Cadence.demand cycle keys bus duration owner t := by
  simp only [onBus,demand,Cadence.demand,Cycle.activeCopies]
  generalize keys.eraseDups = ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : bus k = owner
    · by_cases zero : duration k = 0
      · simp [h,zero,ih]
      · simp [h,Nat.pos_of_ne_zero zero,ih]
    · simp [h,ih]

end Bus

private def starts :=
  mix.keys.filterMap fun k =>
    if 0 < mix.duration k then some (mix.cycle k).first else none

private theorem demand_positive (t : Nat) :
    0 < mix.demand t ↔ ∃ k ∈ mix.keys, 0 < (mix.cycle k).activeCopies (mix.duration k) t := by
  unfold demand
  generalize mix.keys = ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,List.mem_cons,or_and_right,exists_or,exists_eq_left,← ih]
    omega

/-- Earliest start of a positive-duration clip, or none for a silent mix. -/
def firstActive? := mix.starts.min?

theorem firstActive_spec :
    match mix.firstActive? with
    | none => ∀ t, mix.demand t < 1
    | some t => 1 ≤ mix.demand t ∧ ∀ u, 1 ≤ mix.demand u → t ≤ u := by
  have covers (u : Nat) (hu : 1 ≤ mix.demand u) : ∃ t ∈ mix.starts, t ≤ u := by
    obtain ⟨k,hk,pos⟩ := (mix.demand_positive u).mp hu
    have len : 0 < mix.duration k := by
      by_cases e : mix.duration k = 0
      · simp [Cycle.activeCopies,e] at pos
      · omega
    refine ⟨_,List.mem_filterMap.mpr ⟨k,hk,ite_eq_left len⟩,?_⟩
    rw [Cycle.activeCopies_eq_count_sub] at pos
    simpa [Cycle.due] using ((mix.cycle k).lt_count 0 u).mp (by omega)
  unfold firstActive?
  cases h : mix.starts.min? with
  | none =>
    intro t
    apply Nat.lt_of_not_ge
    intro hit
    obtain ⟨v,hv,_⟩ := covers _ hit
    rw [List.min?_eq_none_iff.mp h] at hv
    contradiction
  | some t =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp h
    constructor
    · obtain ⟨k,hk,hit⟩ := List.mem_filterMap.mp mem
      split at hit
      next len =>
        cases hit
        apply (mix.demand_positive _).mpr
        refine ⟨k,hk,?_⟩
        rw [Cycle.activeCopies_eq_count_sub]
        simp [Cycle.count,show (mix.cycle k).first < (mix.cycle k).first + mix.duration k by omega]
      · contradiction
    · intro u ok
      obtain ⟨v,m,le⟩ := covers u ok
      exact Nat.le_trans (least v m) le

end Mix

namespace Timing
variable {K I : Type} [DecidableEq K] [DecidableEq I] (timing : Timing K)
  (keys : List K) (bus : K → I) (duration : K → Nat) (owner : I)

/-- Select a bus on a shared clock. Keep zero-duration tracks so the
candidate ticks match the original timing, even when a clip is silent. -/
def toMix : Mix K :=
  ⟨keys.eraseDups.filter (fun k => bus k == owner),timing.cycle,duration,timing.period,
    timing.positive,fun _ _ => Nat.dvd_refl _⟩

theorem toMix_demand (t : Nat) :
    (timing.toMix keys bus duration owner).demand t = timing.demand keys bus duration owner t :=
  rfl

end Timing
end Gamelib.Cadence
