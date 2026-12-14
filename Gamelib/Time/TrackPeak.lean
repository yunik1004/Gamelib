import Gamelib.Time.CycleIntersection
import Gamelib.Time.Pulse
import Std.Data.HashSet
import Gamelib.Core.Threshold
import Gamelib.Time.TrackBookings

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

private def load (duration t : Nat) := c.before (t+1) - c.before (t+1-duration)

private theorem load_eq (duration t : Nat) :
    c.load duration t = c.count t - {c with first := c.first + duration}.count t := by
  have eq : c.before (t+1-duration) = {c with first := c.first + duration}.count t := by
    have same (i : Nat) :
        i < c.before (t+1-duration) ↔ i < {c with first := c.first + duration}.count t := by
      rw [lt_before,lt_count]
      unfold due
      dsimp
      omega
    have := same (c.before (t+1-duration))
    have := same ({c with first := c.first + duration}.count t)
    omega
  rw [load,eq]
  simp [before]

private theorem load_step (duration t : Nat) :
    c.load duration t ≤ c.load duration (t+c.period) ∧
    (c.first + duration ≤ t+c.period → c.load duration (t+c.period) = c.load duration t) := by
  let e := {c with first := c.first + duration}
  have ends : e.count (t+c.period) =
      if c.first + duration ≤ t + c.period then e.count t + 1 else 0 := e.count_step t
  rw [load_eq,load_eq,c.count_step,ends]
  unfold e
  have start := c.lt_count 0 t
  simp [due] at start
  split <;> split <;> omega

private theorem bounded (duration phase rounds n : Nat)
    (ready : c.first + duration ≤ phase + c.period * rounds) :
    c.load duration (phase + c.period * n) ≤ c.load duration (phase + c.period * rounds) := by
  let f := fun i => c.load duration (phase + c.period * i)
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
    c.load duration t ≤ c.load duration u := by
  rw [load_eq,load_eq]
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
    c.load duration t ≤ c.load duration (t+p) := by
  obtain ⟨n,rfl⟩ := dvd
  induction n with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Nat.le_trans ih (c.load_step ..).1

private theorem span_bound {p : Nat} (dvd : c.period ∣ p) (duration phase rounds n : Nat)
    (ready : c.first + duration ≤ phase + p * rounds) :
    c.load duration (phase + p * n) ≤ c.load duration (phase + p * rounds) := by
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

/-- Maximum number of overlapping copies of one repeating clip. -/
def peakCopies (duration : Nat) := (duration + c.period - 1) / c.period

private theorem copies_bounds (duration : Nat) :
    duration ≤ c.peakCopies duration * c.period ∧
      (0 < duration → (c.peakCopies duration - 1) * c.period < duration) := by
  let n := c.peakCopies duration
  have pos := c.positive
  have lt : duration + c.period - 1 < (n+1) * c.period :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self n)
  have le : n * c.period ≤ duration + c.period - 1 := Nat.div_mul_le_self _ _
  rw [Nat.succ_mul] at lt
  change duration ≤ n * c.period ∧ (0 < duration → (n - 1) * c.period < duration)
  rw [Nat.sub_mul,Nat.one_mul]
  omega

private theorem load_bound (duration t : Nat) : c.load duration t ≤ c.peakCopies duration := by
  let e := {c with first := c.first + duration}
  have high := (c.copies_bounds duration).1
  have last := e.lt_count (e.count t) t
  have next := c.lt_count (e.count t + c.peakCopies duration) t
  unfold due at last next
  change _ ↔ c.first + duration + e.count t * c.period ≤ t at last
  rw [Nat.add_mul] at next
  rw [load_eq]
  change c.count t - e.count t ≤ _
  omega

/-- Repeated starts after enough earlier copies have accumulated to
reach the maximum. Other ticks may reach the same maximum. -/
def peakStarts (duration : Nat) : Cycle :=
  {c with first := c.due (c.peakCopies duration - 1)}

/-- Ticks at which this clip has its maximum number of active copies.
A silent track always attains its maximum of zero. -/
def peakPulse (duration : Nat) : Pulse :=
  if duration = 0 then ⟨⟨0,1,by decide⟩,1⟩
  else ⟨c.peakStarts duration,duration - (c.peakCopies duration - 1) * c.period⟩

private theorem load_peak_iff (duration t : Nat) :
    c.load duration t = c.peakCopies duration ↔ (c.peakPulse duration).Active t := by
  have upper := c.load_bound duration t
  by_cases zero : duration = 0
  · have h : c.peakCopies duration < 1 := by
      rw [peakCopies,Nat.div_lt_iff_lt_mul c.positive,Nat.one_mul]
      have := c.positive
      omega
    exact iff_of_true (by omega) (by
      simp [peakPulse,zero,Pulse.Active,due]
      exact ⟨t,by omega,by omega⟩)
  let n := c.peakCopies duration
  let e := {c with first := c.first + duration}
  have low : (n-1)*c.period < duration := (c.copies_bounds duration).2 (by omega)
  have pos : 0 < n := by
    have h : duration ≤ n * c.period := (c.copies_bounds duration).1
    by_cases hn : n = 0
    · rw [hn,Nat.zero_mul] at h
      omega
    omega
  simp only [peakPulse,ite_eq_right zero,Pulse.Active,peakStarts,due]
  rw [load_eq] at upper ⊢
  change c.count t - e.count t ≤ n at upper
  change c.count t - e.count t = n ↔ ∃ i,
    c.first + (n-1)*c.period + i*c.period ≤ t ∧
    t < c.first + (n-1)*c.period + i*c.period + (duration - (n-1)*c.period)
  have bounds (i : Nat) :
      (n-1+i < c.count t ↔ c.first + ((n-1)*c.period + i*c.period) ≤ t) ∧
      (i < e.count t ↔ c.first + duration + i*c.period ≤ t) := by
    rw [c.lt_count,e.lt_count]
    simp [due,Nat.add_mul,e]
  constructor
  · intro eq
    have := bounds (e.count t)
    exact ⟨e.count t,by omega,by omega⟩
  · rintro ⟨i,lo,hi⟩
    have := bounds i
    omega

private theorem load_peak {duration t : Nat} (hit : (c.peakStarts duration).Occurs t) :
    c.load duration t = c.peakCopies duration := by
  apply (c.load_peak_iff duration t).mpr
  by_cases zero : duration = 0
  · simp [peakPulse,zero,Pulse.Active,due]
    exact ⟨t,by omega,by omega⟩
  obtain ⟨i,rfl⟩ := ((c.peakStarts duration).occurs_iff t).mp hit
  have := (c.copies_bounds duration).2 (by omega)
  simp only [peakPulse,ite_eq_right zero,Pulse.Active]
  exact ⟨i,Nat.le_refl _,by omega⟩

private def baseLoad (duration t : Nat) := min (c.count t) (c.peakCopies duration - 1)

private def extra (duration : Nat) : Pulse :=
  if duration = 0 then ⟨c,0⟩ else c.peakPulse duration

private theorem base_mono (duration : Nat) {a b : Nat} (le : a ≤ b) :
    c.baseLoad duration a ≤ c.baseLoad duration b := by
  unfold baseLoad
  by_cases leCount : c.count a ≤ c.count b
  · omega
  have bad := Nat.lt_of_not_ge leCount
  have := (c.lt_count _ b).mpr (Nat.le_trans ((c.lt_count _ a).mp bad) le)
  omega

private theorem base_ready (duration t u : Nat) (h : c.first + duration ≤ u) :
    c.baseLoad duration t ≤ c.baseLoad duration u := by
  by_cases pos : 0 < duration
  · have low := (c.copies_bounds duration).2 pos
    have enough := c.lt_count (c.peakCopies duration - 1) u
    unfold due at enough
    unfold baseLoad
    omega
  · have z : c.peakCopies duration < 1 := by
      rw [peakCopies,Nat.div_lt_iff_lt_mul c.positive,Nat.one_mul]
      have := c.positive
      omega
    unfold baseLoad
    omega

private theorem split_load (duration t : Nat) :
    c.load duration t = c.baseLoad duration t + if (c.extra duration).active t then 1 else 0 := by
  by_cases zero : duration = 0
  · subst duration
    have z : c.peakCopies 0 < 1 := by
      rw [peakCopies,Nat.div_lt_iff_lt_mul c.positive,Nat.one_mul]
      have := c.positive
      omega
    simp [extra,Pulse.active,baseLoad,load,show c.peakCopies 0 = 0 by omega]
  let n := c.peakCopies duration
  let e := {c with first := c.first + duration}
  have low : (n-1)*c.period < duration := (c.copies_bounds duration).2 (by omega)
  have pos : 0 < n := by
    have h : duration ≤ n * c.period := (c.copies_bounds duration).1
    by_cases hn : n = 0
    · rw [hn,Nat.zero_mul] at h
      omega
    omega
  have base : min (c.count t) (n-1) ≤ c.count t - e.count t := by
    by_cases none : e.count t = 0
    · omega
    have prev := (e.lt_count (e.count t-1) t).mp (by omega)
    change c.first + duration + (e.count t-1)*c.period ≤ t at prev
    have reach := c.lt_count (e.count t-1+(n-1)) t
    rw [due,Nat.add_mul] at reach
    omega
  have maxLoad := c.load_bound duration t
  simp only [extra,ite_eq_right zero,Pulse.active_iff,← load_peak_iff,baseLoad]
  rw [load_eq] at maxLoad ⊢
  change c.count t - e.count t ≤ n at maxLoad
  change c.count t - e.count t = min (c.count t) (n-1) + if c.count t - e.count t = n then 1 else 0
  split <;> omega

end Cycle

namespace Cadence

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
  (mix.keys.map fun k => (mix.cycle k).load (mix.duration k) t).sum

private theorem load_le {t u : Nat}
    (le : ∀ k ∈ mix.keys,
      (mix.cycle k).load (mix.duration k) t ≤ (mix.cycle k).load (mix.duration k) u) :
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

private def collect (seen : Std.HashSet Nat) (out : List Nat) : List Nat → List Nat
  | [] => out.reverse
  | x :: xs =>
    if x ∈ seen then collect seen out xs
    else collect (seen.insert x) (x :: out) xs

private theorem mem_collect (seen : Std.HashSet Nat) (out xs : List Nat) (n : Nat) :
    n ∈ collect seen out xs ↔ n ∈ out ∨ (n ∈ xs ∧ n ∉ seen) := by
  induction xs generalizing seen out with
  | nil => simp [collect]
  | cons x xs ih =>
    rw [collect]
    split <;> simp only [ih,List.mem_cons,Std.HashSet.mem_insert] <;> grind

private theorem collect_length (seen : Std.HashSet Nat) (out xs : List Nat) :
    (collect seen out xs).length ≤ out.length + xs.length := by
  induction xs generalizing seen out with
  | nil => simp [collect]
  | cons x xs ih =>
    rw [collect,List.length_cons]
    split
    · exact Nat.le_trans (ih seen out) (by omega)
    · have h := ih (seen.insert x) (x :: out)
      rw [List.length_cons] at h
      omega

private def distinct (xs : List Nat) := collect ∅ [] xs

private theorem mem_distinct {x : Nat} {xs : List Nat} : x ∈ distinct xs ↔ x ∈ xs := by
  simp [distinct,mem_collect]

private def phases := 0 :: mix.keys.flatMap fun k => (mix.cycle k).phases mix.period

private theorem phases_length : mix.phases.length = mix.startCount + 1 := by
  simp [phases,startCount,List.length_flatMap,Cycle.phases]

/-- Check tick zero and the distinct start phases after the initial buildup. -/
def peakCandidates :=
  let base := mix.period * mix.rounds
  0 :: (distinct mix.phases).map (· + base)

theorem peakCandidates_length_le : mix.peakCandidates.length ≤ mix.startCount + 2 := by
  have h := collect_length ∅ [] mix.phases
  simp only [List.length_nil,Nat.zero_add,mix.phases_length] at h
  simp only [peakCandidates,List.length_cons,List.length_map,distinct]
  omega

/-- Sum of the separate track peaks. It can exceed the actual peak. -/
def upperBound :=
  (mix.keys.map fun k => (mix.cycle k).peakCopies (mix.duration k)).sum

private theorem saturated (t : Nat) :
    mix.demand t ≤ mix.upperBound ∧
    (mix.demand t = mix.upperBound ↔ ∀ k ∈ mix.keys,
      (mix.cycle k).load (mix.duration k) t = (mix.cycle k).peakCopies (mix.duration k)) := by
  unfold demand upperBound
  generalize mix.keys = ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons,← ih.2]
    have := (mix.cycle k).load_bound (mix.duration k) t
    omega

/-- Common start ticks after all tracks have reached their maximum overlap.
Long clips can also reach the combined peak between starts. -/
def alignedStarts :=
  Cycle.common (mix.keys.map fun k => (mix.cycle k).peakStarts (mix.duration k))

theorem aligned_peak {c : Cycle} (hit : c ∈ mix.alignedStarts) :
    mix.demand c.first = mix.upperBound := by
  have all := (Cycle.common_spec _ c.first).mp ⟨c,hit,Nat.le_refl _,by simp⟩
  exact (mix.saturated c.first).2.mpr fun k mem =>
    (mix.cycle k).load_peak (all _ (List.mem_map_of_mem mem))

/-- Periodic windows in which each track separately reaches its peak. -/
def peakPulses := mix.keys.map fun k => (mix.cycle k).peakPulse (mix.duration k)

theorem peakPulses_iff (t : Nat) :
    (∀ p ∈ mix.peakPulses, p.Active t) ↔ mix.upperBound ≤ mix.demand t := by
  simp only [peakPulses,List.forall_mem_map,← Cycle.load_peak_iff,← (mix.saturated t).2]
  have := (mix.saturated t).1
  omega

private def usePulses : Bool := Cycle.Pulse.combinations mix.peakPulses ≤ mix.startCount

private def jointPeak :=
  if mix.usePulses then Cycle.Pulse.firstCommon mix.peakPulses else none

private theorem jointPeak_bound {t : Nat} (h : mix.jointPeak = some t) :
    mix.upperBound ≤ mix.demand t := by
  unfold jointPeak at h
  split at h
  · have spec := Cycle.Pulse.firstCommon_spec mix.peakPulses
    rw [h] at spec
    exact (mix.peakPulses_iff t).mp spec.1
  · contradiction

private def baseline (t : Nat) :=
  (mix.keys.map fun k => (mix.cycle k).baseLoad (mix.duration k) t).sum

private def extras := mix.keys.map fun k => (mix.cycle k).extra (mix.duration k)

private theorem decomposition (t : Nat) :
    mix.demand t = mix.baseline t + Cycle.Pulse.concurrent mix.extras t := by
  unfold demand baseline extras Cycle.Pulse.concurrent
  generalize mix.keys = ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    rw [Cycle.split_load]
    omega

private def settled :=
  (0 :: mix.keys.map fun k => (mix.cycle k).first + mix.duration k).max (by simp)

private theorem baseline_le {t u : Nat} (le : t ≤ u ∨ mix.settled ≤ u) :
    mix.baseline t ≤ mix.baseline u := by
  have track (k) (mem : k ∈ mix.keys) :
      (mix.cycle k).baseLoad (mix.duration k) t ≤ (mix.cycle k).baseLoad (mix.duration k) u := by
    rcases le with h | h
    · exact (mix.cycle k).base_mono _ h
    have m : (mix.cycle k).first + mix.duration k ∈
        0 :: mix.keys.map fun j => (mix.cycle j).first + mix.duration j :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem mem)
    exact (mix.cycle k).base_ready _ t u (Nat.le_trans (List.le_max_of_mem m) h)
  unfold baseline
  generalize mix.keys = ks at track ⊢
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [List.forall_mem_cons] at track
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add track.1 (ih track.2)

/-- Upper bound on the number of offset combinations for all subsets of
tracks that might overlap, independent of the common period. -/
def overlapCount := Cycle.Pulse.subsetCount mix.extras

private def useSubsets : Bool := mix.overlapCount ≤ mix.startCount

private def subsetPeak :=
  let times := (Cycle.Pulse.overlaps mix.extras).map fun e => e.1.due (e.1.before mix.settled)
  (0 :: times).maxOn mix.demand (by simp)

private theorem subsetPeak_spec (t : Nat) : mix.demand t ≤ mix.demand mix.subsetPeak := by
  obtain ⟨c,m,_⟩ := (Cycle.Pulse.overlaps_spec mix.extras t).2
  let u := c.due (c.before mix.settled)
  have occurs := (c.occurs_iff u).mpr ⟨_,rfl⟩
  have bound : Cycle.Pulse.concurrent mix.extras t ≤ Cycle.Pulse.concurrent mix.extras u :=
    (Cycle.Pulse.overlaps_spec mix.extras u).1 _ m occurs
  have ready : mix.settled ≤ u := by
    exact Nat.le_of_not_gt fun lt =>
      Nat.lt_irrefl _ ((c.lt_before _ _).mpr lt)
  have mem : u ∈ 0 :: (Cycle.Pulse.overlaps mix.extras).map fun e => e.1.due (e.1.before mix.settled) :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem m)
  apply Nat.le_trans _ (List.le_apply_maxOn_of_mem (f := mix.demand) mem)
  rw [mix.decomposition t,mix.decomposition u]
  exact Nat.add_le_add (mix.baseline_le (.inr ready)) bound

private def phasePeak :=
  mix.peakCandidates.maxOn mix.demand (by simp [peakCandidates])

/-- One tick of maximum demand. Prefer an aligned start when available. -/
def peakTick :=
  match mix.alignedStarts with
  | some c => c.first
  | none =>
    match mix.jointPeak with
    | some t => t
    | none => if mix.useSubsets then mix.subsetPeak else mix.phasePeak

def peakDemand := mix.demand mix.peakTick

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

private theorem phasePeak_spec (t : Nat) :
    mix.demand t ≤ mix.demand mix.phasePeak := by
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

theorem peakDemand_spec (t : Nat) : mix.demand t ≤ mix.peakDemand := by
  unfold peakDemand peakTick
  cases h : mix.alignedStarts with
  | none =>
    cases j : mix.jointPeak with
    | none =>
      dsimp only
      split
      · exact mix.subsetPeak_spec t
      · exact mix.phasePeak_spec t
    | some u => exact Nat.le_trans (mix.saturated t).1 (mix.jointPeak_bound j)
  | some c =>
    rw [show mix.demand c.first = mix.upperBound from mix.aligned_peak h]
    exact (mix.saturated t).1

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

private def firstAt (target a : Nat) : Option Nat :=
  let test := fun i => decide (target ≤ mix.demand (a + mix.period * i))
  let r := mix.rounds
  if test r then some (a + mix.period * Threshold.least test r) else none

private theorem firstAt_spec (target a : Nat) :
    match mix.firstAt target a with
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

private def starts :=
  mix.keys.filterMap fun k =>
    if 0 < mix.duration k then some (mix.cycle k).first else none

private theorem demand_positive (t : Nat) :
    0 < mix.demand t ↔ ∃ k ∈ mix.keys, 0 < (mix.cycle k).load (mix.duration k) t := by
  unfold demand
  generalize mix.keys = ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,List.mem_cons,or_and_right,exists_or,exists_eq_left,← ih]
    omega

private theorem starts_spec :
    match mix.starts.min? with
    | none => ∀ t, mix.demand t < 1
    | some t => 1 ≤ mix.demand t ∧ ∀ u, 1 ≤ mix.demand u → t ≤ u := by
  have covers (u : Nat) (hu : 1 ≤ mix.demand u) : ∃ t ∈ mix.starts, t ≤ u := by
    obtain ⟨k,hk,pos⟩ := (mix.demand_positive u).mp hu
    have len : 0 < mix.duration k := by
      by_cases e : mix.duration k = 0
      · simp [Cycle.load,e] at pos
      · omega
    refine ⟨_,List.mem_filterMap.mpr ⟨k,hk,ite_eq_left len⟩,?_⟩
    rw [Cycle.load_eq] at pos
    simpa [Cycle.due] using ((mix.cycle k).lt_count 0 u).mp (by omega)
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
        rw [Cycle.load_eq]
        simp [Cycle.count,show (mix.cycle k).first < (mix.cycle k).first + mix.duration k by omega]
      · contradiction
    · intro u ok
      obtain ⟨v,m,le⟩ := covers u ok
      exact Nat.le_trans (least v m) le

private def subsetAt (target : Nat) (e : Cycle × Nat) : Option Nat :=
  let test := fun i => decide (target ≤ mix.baseline (e.1.due i) + e.2)
  if test (e.1.before mix.settled) then some (e.1.due (Threshold.least test (e.1.before mix.settled))) else none

private theorem subsetAt_spec (target : Nat) (e : Cycle × Nat) :
    match mix.subsetAt target e with
    | none => ∀ i, mix.baseline (e.1.due i) + e.2 < target
    | some t => e.1.Occurs t ∧ target ≤ mix.baseline t + e.2 ∧
        ∀ i, target ≤ mix.baseline (e.1.due i) + e.2 → t ≤ e.1.due i := by
  let test := fun i => decide (target ≤ mix.baseline (e.1.due i) + e.2)
  have mono {i j : Nat} (le : i ≤ j) : e.1.due i ≤ e.1.due j :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
  unfold subsetAt
  dsimp only
  by_cases ok : test (e.1.before mix.settled)
  · rw [ite_eq_left ok]
    have spec := Threshold.least_spec test
      (fun i => target ≤ mix.baseline (e.1.due i) + e.2)
      (fun _ => decide_eq_true_iff)
      (fun hit le => Nat.le_trans hit (Nat.add_le_add_right (mix.baseline_le (.inl (mono le))) _))
      (e.1.before mix.settled) (of_decide_eq_true ok)
    exact ⟨(e.1.occurs_iff _).mpr ⟨_,rfl⟩,spec.1,fun i h => mono (spec.2 i h)⟩
  · rw [ite_eq_right ok]
    intro i
    have ready : mix.settled ≤ e.1.due (e.1.before mix.settled) := by
      exact Nat.le_of_not_gt fun lt =>
        Nat.lt_irrefl _ ((e.1.lt_before _ _).mpr lt)
    exact Nat.lt_of_not_ge fun hit => ok (decide_eq_true
      (Nat.le_trans hit (Nat.add_le_add_right (mix.baseline_le (.inr ready)) _)))

private def subsetFirst (target : Nat) :=
  ((Cycle.Pulse.overlaps mix.extras).filterMap (mix.subsetAt target)).min?

private theorem subsetFirst_spec (target : Nat) :
    match mix.subsetFirst target with
    | none => ∀ t, mix.demand t < target
    | some t => target ≤ mix.demand t ∧ ∀ u, target ≤ mix.demand u → t ≤ u := by
  let hits := (Cycle.Pulse.overlaps mix.extras).filterMap (mix.subsetAt target)
  have covers (u : Nat) (ok : target ≤ mix.demand u) : ∃ t ∈ hits, t ≤ u := by
    obtain ⟨c,m,hc⟩ := (Cycle.Pulse.overlaps_spec mix.extras u).2
    obtain ⟨i,eq⟩ := (c.occurs_iff u).mp hc
    let e := (c,Cycle.Pulse.concurrent mix.extras u)
    have pass : target ≤ mix.baseline (e.1.due i) + e.2 := by
      rw [mix.decomposition u] at ok
      change target ≤ mix.baseline (c.due i) + _
      rwa [← eq]
    have spec := mix.subsetAt_spec target e
    cases h : mix.subsetAt target e <;> rw [h] at spec
    · exact (Nat.not_lt_of_ge pass (spec i)).elim
    next t =>
      exact ⟨t,List.mem_filterMap.mpr ⟨e,m,h⟩,Nat.le_trans (spec.2.2 i pass) (Nat.le_of_eq eq.symm)⟩
  unfold subsetFirst
  cases h : hits.min? with
  | none =>
    intro t
    apply Nat.lt_of_not_ge
    intro ok
    obtain ⟨v,mem,_⟩ := covers t ok
    rw [List.min?_eq_none_iff.mp h] at mem
    contradiction
  | some t =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨e,m,eq⟩ := List.mem_filterMap.mp mem
    have spec := mix.subsetAt_spec target e
    rw [eq] at spec
    have bound := (Cycle.Pulse.overlaps_spec mix.extras t).1 _ m spec.1
    dsimp only
    rw [mix.decomposition t]
    refine ⟨Nat.le_trans spec.2.1 (Nat.add_le_add_left bound _),?_⟩
    intro u ok
    obtain ⟨v,hv,le⟩ := covers u ok
    exact Nat.le_trans (least v hv) le

/-- Earliest tick reaching a demand threshold. Use limit + 1 to locate
the first overload, or peakDemand to locate the first peak. -/
def firstDemand (target : Nat) : Option Nat :=
  if target ≤ mix.demand 0 then some 0
  else if target = 1 then mix.starts.min?
  else if mix.upperBound < target then none
  else if target = mix.upperBound ∧ mix.usePulses then
    Cycle.Pulse.firstCommon mix.peakPulses
  else if mix.useSubsets then mix.subsetFirst target
  else ((distinct mix.phases).filterMap (mix.firstAt target)).min?

theorem firstDemand_spec (target : Nat) :
    match mix.firstDemand target with
    | none => ∀ t, mix.demand t < target
    | some t => target ≤ mix.demand t ∧
        ∀ u, target ≤ mix.demand u → t ≤ u := by
  let hits := (distinct mix.phases).filterMap
    (mix.firstAt target)
  have covers (u : Nat) (ok : target ≤ mix.demand u) :
      ∃ t ∈ hits, t ≤ u := by
    obtain ⟨v,vu,phase,bound⟩ := mix.representative u
    have hv := Nat.le_trans ok bound
    have spec := mix.firstAt_spec target (v % mix.period)
    cases eq : mix.firstAt target (v % mix.period) <;> rw [eq] at spec
    · have := spec (v / mix.period)
      rw [Nat.mod_add_div] at this
      omega
    next t =>
      refine ⟨t,List.mem_filterMap.mpr ⟨_,mem_distinct.mpr phase,eq⟩,?_⟩
      apply Nat.le_trans _ vu
      simpa only [Nat.mod_add_div] using spec.2 (v / mix.period) (by rwa [Nat.mod_add_div])
  unfold firstDemand
  by_cases initial : target ≤ mix.demand 0
  · rw [ite_eq_left initial]
    exact ⟨initial,fun _ _ => Nat.zero_le _⟩
  rw [ite_eq_right initial]
  by_cases one : target = 1
  · subst target
    rw [ite_eq_left rfl]
    exact mix.starts_spec
  rw [ite_eq_right one]
  by_cases high : mix.upperBound < target
  · rw [ite_eq_left high]
    exact fun t => Nat.lt_of_le_of_lt (mix.saturated t).1 high
  rw [ite_eq_right high]
  by_cases fast : target = mix.upperBound ∧ mix.usePulses
  · rw [ite_eq_left fast]
    have spec := Cycle.Pulse.firstCommon_spec mix.peakPulses
    rw [fast.1]
    cases h : Cycle.Pulse.firstCommon mix.peakPulses <;> rw [h] at spec
    · exact fun t => Nat.lt_of_not_ge fun le => spec t ((mix.peakPulses_iff t).mpr le)
    · exact ⟨(mix.peakPulses_iff _).mp spec.1,
        fun u le => spec.2 u ((mix.peakPulses_iff u).mpr le)⟩
  · rw [ite_eq_right fast]
    by_cases small : mix.useSubsets
    · rw [ite_eq_left small]
      exact mix.subsetFirst_spec target
    rw [ite_eq_right small]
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

section Bus
variable [DecidableEq K] [DecidableEq I] (keys : List K) (cycle : K → Cycle)
  (bus : K → I) (duration : K → Nat) (owner : I)

theorem onBus_demand (t : Nat) :
    (onBus keys cycle bus duration owner).demand t =
      Cadence.demand cycle keys bus duration owner t := by
  simp only [onBus,demand,Cadence.demand,Cycle.load]
  generalize keys.eraseDups = ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : bus k = owner
    · by_cases zero : duration k = 0
      · simp [h,zero,ih]
      · simp [h,Nat.pos_of_ne_zero zero,ih]
    · simp [h,ih]

/-- The peak is the least channel budget that covers every finite window. -/
theorem peakDemand_le_iff (limit : Nat) :
    (onBus keys cycle bus duration owner).peakDemand ≤ limit ↔
      ∀ w, (Booking.channels owner (Cadence.bookings cycle keys bus duration w)).length ≤ limit := by
  simp only [Cadence.channels_iff,← onBus_demand]
  let m := onBus keys cycle bus duration owner
  constructor
  · exact fun h _ t _ => Nat.le_trans (m.peakDemand_spec t) h
  · intro h
    exact h ⟨m.peakTick,m.peakTick+1,by omega⟩ m.peakTick (by simp [Window.active])

end Bus
end Mix

namespace Timing
variable {K I : Type} [DecidableEq K] [DecidableEq I] (timing : Timing K)
  (keys : List K) (bus : K → I) (duration : K → Nat) (owner : I)

private def mix : Mix K :=
  ⟨keys.eraseDups.filter (fun k => bus k == owner),timing.cycle,duration,timing.period,
    timing.positive,fun _ _ => Nat.dvd_refl _⟩

/-- Check tick zero and the distinct start phases after the initial buildup. -/
def peakCandidates := (timing.mix keys bus duration owner).peakCandidates

/-- One tick of maximum demand, possibly later than the first peak. -/
def peakTick := (timing.mix keys bus duration owner).phasePeak

def peakDemand := timing.demand keys bus duration owner (timing.peakTick keys bus duration owner)

/-- Earliest tick reaching the threshold, or none if it is never reached. -/
def firstDemand (target : Nat) := (timing.mix keys bus duration owner).firstDemand target

theorem peakDemand_spec (t : Nat) :
    timing.demand keys bus duration owner t ≤ timing.peakDemand keys bus duration owner := by
  exact (timing.mix keys bus duration owner).phasePeak_spec t

/-- A channel budget covers every finite playback window exactly when
it covers the peak of the unbounded schedule. -/
theorem peakDemand_le_iff (limit : Nat) :
    timing.peakDemand keys bus duration owner ≤ limit ↔
      ∀ w, (Booking.channels owner (timing.bookings keys bus duration w)).length ≤ limit := by
  simp only [channels_iff]
  constructor
  · exact fun h _ t _ => Nat.le_trans (timing.peakDemand_spec keys bus duration owner t) h
  · intro h
    let t := timing.peakTick keys bus duration owner
    exact h ⟨t,t+1,by omega⟩ t (by simp [Window.active])

theorem firstDemand_spec (target : Nat) :
    match timing.firstDemand keys bus duration owner target with
    | none => ∀ t, timing.demand keys bus duration owner t < target
    | some t => target ≤ timing.demand keys bus duration owner t ∧
        ∀ u, target ≤ timing.demand keys bus duration owner u → t ≤ u := by
  exact (timing.mix keys bus duration owner).firstDemand_spec target

end Timing
end Cadence
end Gamelib
