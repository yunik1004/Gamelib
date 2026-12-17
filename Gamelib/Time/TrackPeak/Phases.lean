import Gamelib.Time.CycleIndices
import Gamelib.Time.TrackBookings.Demand
import Gamelib.Time.TrackPeak.Mix
import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Threshold.Basic

/-! Search the distinct start phases of a common period for peak demand and threshold crossings. -/

namespace Gamelib

namespace Cycle
variable (c : Cycle)

private theorem count_step (t : Nat) :
    c.count (t + c.period) = if c.first ≤ t + c.period then c.count t + 1 else 0 := by
  have step (i : Nat) :
      i + 1 < c.count (t + c.period) ↔ i < c.count t := by
    rw [lt_count,lt_count]
    simp [due,Nat.succ_mul,← Nat.add_assoc]
  have zero := c.lt_count 0 (t + c.period)
  simp only [due,Nat.zero_mul,Nat.add_zero] at zero
  split
  · have := step (c.count t)
    have := step (c.count t - 1)
    omega
  · omega

private theorem load_step (duration t : Nat) :
    c.activeCopies duration t ≤ c.activeCopies duration (t+c.period) ∧
    (c.first + duration ≤ t+c.period → c.activeCopies duration (t+c.period) = c.activeCopies duration t) := by
  let e := {c with first := c.first + duration}
  have ends : e.count (t+c.period) =
      if c.first + duration ≤ t + c.period then e.count t + 1 else 0 := e.count_step t
  rw [activeCopies_eq_count_sub,activeCopies_eq_count_sub,c.count_step,ends]
  unfold e
  have start := c.lt_count 0 t
  simp [due] at start
  split <;> split <;> omega

private theorem bounded (duration phase rounds n : Nat)
    (ready : c.first + duration ≤ phase + c.period * rounds) :
    c.activeCopies duration (phase + c.period * n) ≤ c.activeCopies duration (phase + c.period * rounds) := by
  let f := fun i => c.activeCopies duration (phase + c.period * i)
  have step (i : Nat) : f i ≤ f (i+1) ∧ (rounds ≤ i → f (i+1) = f i) := by
    simp only [f,Nat.mul_succ,← Nat.add_assoc]
    have h := c.load_step duration (phase + c.period*i)
    exact ⟨h.1,fun le => h.2 (by have := Nat.mul_le_mul_left c.period le; omega)⟩
  change f n ≤ f rounds
  rcases Nat.le_total n rounds with le | le
  · have mono (i j : Nat) (h : i ≤ j) : f i ≤ f j := by
      induction h with
      | refl => exact Nat.le_refl _
      | step _ ih => exact Nat.le_trans ih (step _).1
    exact mono _ _ le
  · induction le with
    | refl => exact Nat.le_refl _
    | step le ih => rw [(step _).2 le]; exact ih

private def latest (t : Nat) :=
  if c.count t = 0 then 0 else c.due (c.count t - 1)

private theorem latest_le (t : Nat) : c.latest t ≤ t := by
  unfold latest
  split
  · exact Nat.zero_le _
  · exact (c.lt_count ..).mp (by omega)

private theorem load_le_latest (duration t u : Nat) (lo : c.latest t ≤ u) (hi : u ≤ t) :
    c.activeCopies duration t ≤ c.activeCopies duration u := by
  rw [activeCopies_eq_count_sub,activeCopies_eq_count_sub]
  have up : c.count t ≤ c.count u := by
    unfold latest at lo
    split at lo
    · omega
    · have := (c.lt_count _ _).mpr lo
      omega
  have down (e : Cycle) : e.count u ≤ e.count t := by
    apply Nat.le_of_not_gt
    intro bad
    have := (e.lt_count _ t).mpr (Nat.le_trans ((e.lt_count _ u).mp bad) hi)
    omega
  have := down {c with first := c.first + duration}
  omega


private theorem span_step {p : Nat} (dvd : c.period ∣ p) (duration t : Nat) :
    c.activeCopies duration t ≤ c.activeCopies duration (t+p) := by
  obtain ⟨n,rfl⟩ := dvd
  induction n with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Nat.le_trans ih (c.load_step ..).1

private theorem span_bound {p : Nat} (dvd : c.period ∣ p) (duration phase rounds n : Nat)
    (ready : c.first + duration ≤ phase + p * rounds) :
    c.activeCopies duration (phase + p * n) ≤ c.activeCopies duration (phase + p * rounds) := by
  obtain ⟨m,rfl⟩ := dvd
  simp only [Nat.mul_assoc] at ready ⊢
  exact c.bounded _ _ _ _ ready

private def phases (p : Nat) :=
  (List.range (p / c.period)).map fun i => c.due i % p

private theorem phase_mem {p : Nat} (pos : 0 < p) (dvd : c.period ∣ p) (i : Nat) :
    c.due i % p ∈ c.phases p := by
  let n := p / c.period
  have hn := Nat.div_pos (Nat.le_of_dvd pos dvd) c.positive
  refine List.mem_map.mpr ⟨i % n,List.mem_range.mpr (Nat.mod_lt _ hn),?_⟩
  have eq : c.due i = c.due (i % n) + p * (i / n) := by
    unfold due
    conv => lhs; arg 2; arg 1; rw [← Nat.mod_add_div i n]
    rw [Nat.add_mul,Nat.add_assoc,Nat.mul_right_comm n,show n * c.period = p from Nat.div_mul_cancel dvd]
  rw [eq,Nat.add_mul_mod_self_left]

end Cycle

namespace Cadence

namespace Mix
variable {K I : Type}

variable (mix : Mix K)

private theorem load_le {t u : Nat}
    (le : ∀ k ∈ mix.keys,
      (mix.cycle k).activeCopies (mix.duration k) t ≤ (mix.cycle k).activeCopies (mix.duration k) u) :
    mix.demand t ≤ mix.demand u := by
  unfold demand
  generalize mix.keys = ks at *
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [List.forall_mem_cons] at le
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add le.1 (ih le.2)

/-- One representative cycle after every track has completed a clip. -/
private def rounds :=
  let ends := mix.keys.map fun k => (mix.cycle k).first + mix.duration k
  (0 :: ends).max (by simp) / mix.period + 1

private theorem mem_distinct {x : Nat} {xs : List Nat} : x ∈ distinctFirst xs ↔ x ∈ xs := by
  simp [distinctFirst_eq]

private def phases := 0 :: mix.keys.flatMap fun k => (mix.cycle k).phases mix.period

private theorem phases_length : mix.phases.length = mix.startCount + 1 := by
  simp [phases,startCount,List.length_flatMap,Cycle.phases]

/-- Check tick zero and the distinct start phases after the initial buildup. -/
def peakCandidates :=
  let base := mix.period * mix.rounds
  0 :: (distinctFirst mix.phases).map (· + base)

theorem peakCandidates_length_le : mix.peakCandidates.length ≤ mix.startCount + 2 := by
  have h := distinctFirst_length mix.phases
  simp only [mix.phases_length] at h
  simp only [peakCandidates,List.length_cons,List.length_map]
  omega

/-- A peak witness among the start phases after the initial buildup and tick zero. -/
def peakTickByPhase :=
  mix.peakCandidates.maxOn mix.demand (by simp [peakCandidates])

private theorem representative (t : Nat) :
    ∃ u, u ≤ t ∧ u % mix.period ∈ mix.phases ∧
      mix.demand t ≤ mix.demand u := by
  let ks := mix.keys
  let times := 0 :: ks.map fun k => (mix.cycle k).latest t
  let u := times.max (by simp [times])
  have mem : u ∈ times := List.max_mem _
  have hi : u ≤ t := by
    rcases List.mem_cons.mp mem with zero | hit
    · omega
    obtain ⟨k,_,eq⟩ := List.mem_map.mp hit
    exact eq ▸ (mix.cycle k).latest_le t
  refine ⟨u,hi,?_,mix.load_le ?_⟩
  · rcases List.mem_cons.mp mem with zero | hit
    · simp [zero,phases]
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp hit
    rw [← eq,Cycle.latest]
    split
    · simp [phases]
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨k,hk,(mix.cycle k).phase_mem mix.positive (mix.divides k hk) _⟩)
  · intro k hk
    have h : (mix.cycle k).latest t ∈ times :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem hk)
    exact (mix.cycle k).load_le_latest _ t u (List.le_max_of_mem h) hi

private theorem ready (phase : Nat) (k : K) (mem : k ∈ mix.keys) :
    (mix.cycle k).first + mix.duration k ≤
      phase + mix.period * mix.rounds := by
  let ends := 0 :: mix.keys.map fun k => (mix.cycle k).first + mix.duration k
  have h : (mix.cycle k).first + mix.duration k ∈ ends :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem mem)
  have bound := List.le_max_of_mem h
  have lt : ends.max (by simp [ends]) < mix.rounds * mix.period :=
    (Nat.div_lt_iff_lt_mul mix.positive).mp (Nat.lt_succ_self _)
  rw [Nat.mul_comm] at lt
  omega

theorem peakTickByPhase_spec (t : Nat) :
    mix.demand t ≤ mix.demand mix.peakTickByPhase := by
  obtain ⟨u,_,phase,le⟩ := mix.representative t
  let r := mix.rounds
  let v := u % mix.period + mix.period * r
  have mem : v ∈ mix.peakCandidates :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_distinct.mpr phase))
  apply Nat.le_trans le
  apply Nat.le_trans _ (List.le_apply_maxOn_of_mem (f := mix.demand) mem)
  apply mix.load_le
  intro k hk
  have h := (mix.cycle k).span_bound (mix.divides k hk) (mix.duration k) (u % mix.period) r
    (u / mix.period) (mix.ready _ k hk)
  simp only [Nat.mod_add_div] at h
  exact h

private theorem phase_mono (a : Nat) {i j : Nat} (le : i ≤ j) :
    mix.demand (a + mix.period * i) ≤
      mix.demand (a + mix.period * j) := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    apply Nat.le_trans ih
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact mix.load_le
      fun k hk => (mix.cycle k).span_step (mix.divides k hk) (mix.duration k) _

private def firstAt (target r a : Nat) : Option Nat :=
  let test := fun i => decide (target ≤ mix.demand (a + mix.period * i))
  if test r then some (a + mix.period * Threshold.least test r) else none

private theorem firstAt_spec (target a : Nat) :
    match mix.firstAt target mix.rounds a with
    | none => ∀ i, mix.demand (a + mix.period * i) < target
    | some t => target ≤ mix.demand t ∧
        ∀ i, target ≤ mix.demand (a + mix.period * i) →
          t ≤ a + mix.period * i := by
  let test := fun i => decide (target ≤ mix.demand (a + mix.period * i))
  let r := mix.rounds
  unfold firstAt
  dsimp only
  by_cases ok : test r
  · rw [ite_eq_left ok]
    have spec := Threshold.least_spec test
      (fun i => target ≤ mix.demand (a + mix.period * i))
      (fun _ => decide_eq_true_iff)
      (fun h le => Nat.le_trans h (mix.phase_mono a le)) r
      (of_decide_eq_true ok)
    exact ⟨spec.1,fun i h => Nat.add_le_add_left (Nat.mul_le_mul_left _ (spec.2 i h)) _⟩
  · rw [ite_eq_right ok]
    intro i
    apply Nat.lt_of_not_ge
    intro h
    apply ok
    apply decide_eq_true
    apply Nat.le_trans h
    exact mix.load_le fun k hk =>
      (mix.cycle k).span_bound (mix.divides k hk) (mix.duration k) a r i (mix.ready a k hk)

-- The adaptive search has already checked tick zero, the first start and the upper bound.
def Internal.scanPhases (target : Nat) : Option Nat :=
  ((distinctFirst mix.phases).filterMap (mix.firstAt target mix.rounds)).min?

theorem Internal.scanPhases_spec (target : Nat) :
    match Internal.scanPhases mix target with
    | none => ∀ t, mix.demand t < target
    | some t => target ≤ mix.demand t ∧
        ∀ u, target ≤ mix.demand u → t ≤ u := by
  let hits := (distinctFirst mix.phases).filterMap
    (mix.firstAt target mix.rounds)
  have covers (u : Nat) (ok : target ≤ mix.demand u) :
      ∃ t ∈ hits, t ≤ u := by
    obtain ⟨v,vu,phase,bound⟩ := mix.representative u
    have hv := Nat.le_trans ok bound
    have spec := mix.firstAt_spec target (v % mix.period)
    cases eq : mix.firstAt target mix.rounds (v % mix.period) <;> rw [eq] at spec
    · have := spec (v / mix.period)
      rw [Nat.mod_add_div] at this
      omega
    next t =>
      refine ⟨t,List.mem_filterMap.mpr ⟨_,mem_distinct.mpr phase,eq⟩,?_⟩
      apply Nat.le_trans _ vu
      simpa only [Nat.mod_add_div] using spec.2 (v / mix.period) (by rwa [Nat.mod_add_div])
  unfold Internal.scanPhases
  cases h : hits.min? with
  | none =>
    intro u
    apply Nat.lt_of_not_ge
    intro ok
    obtain ⟨t,mem,_⟩ := covers u ok
    rw [List.min?_eq_none_iff.mp h] at mem
    contradiction
  | some t =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨a,_,eq⟩ := List.mem_filterMap.mp mem
    have spec := mix.firstAt_spec target a
    rw [eq] at spec
    refine ⟨spec.1,?_⟩
    intro u ok
    obtain ⟨v,m,le⟩ := covers u ok
    exact Nat.le_trans (least v m) le

/-- Find the earliest threshold crossing by searching successive rounds at each
distinct start phase. The number of starts can be large for coprime periods. -/
def firstDemandByPhase (target : Nat) : Option Nat :=
  if target ≤ mix.demand 0 then some 0
  else if target = 1 then mix.firstActive?
  else if mix.upperBound < target then none
  else Internal.scanPhases mix target

theorem firstDemandByPhase_spec (target : Nat) :
    match mix.firstDemandByPhase target with
    | none => ∀ t, mix.demand t < target
    | some t => target ≤ mix.demand t ∧
        ∀ u, target ≤ mix.demand u → t ≤ u := by
  unfold firstDemandByPhase
  by_cases zero : target ≤ mix.demand 0
  · rw [ite_eq_left zero]
    exact ⟨zero,fun _ _ => Nat.zero_le _⟩
  rw [ite_eq_right zero]
  by_cases one : target = 1
  · rw [ite_eq_left one,one]
    exact mix.firstActive_spec
  rw [ite_eq_right one]
  by_cases high : mix.upperBound < target
  · rw [ite_eq_left high]
    exact fun t => Nat.lt_of_le_of_lt (mix.upperBound_spec t).1 high
  rw [ite_eq_right high]
  exact Internal.scanPhases_spec mix target

end Mix

namespace Timing
variable {K I : Type} [DecidableEq K] [DecidableEq I] (timing : Timing K)
  (keys : List K) (bus : K → I) (duration : K → Nat) (owner : I)

/-- Check tick zero and the distinct start phases after the initial buildup. -/
def peakCandidates := (timing.toMix keys bus duration owner).peakCandidates

/-- One tick of maximum demand, possibly later than the first peak. -/
def peakTick := (timing.toMix keys bus duration owner).peakTickByPhase

def peakDemand := timing.demand keys bus duration owner (timing.peakTick keys bus duration owner)

theorem peakDemand_spec (t : Nat) :
    timing.demand keys bus duration owner t ≤ timing.peakDemand keys bus duration owner := by
  exact (timing.toMix keys bus duration owner).peakTickByPhase_spec t

end Timing
end Cadence
end Gamelib
