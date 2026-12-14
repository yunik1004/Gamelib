import Gamelib.Time.Cadence
import Gamelib.Time.Schedule

namespace Gamelib

namespace Cycle
variable (c : Cycle)

theorem lt_count (i t : Nat) : i < c.count t ↔ c.due i ≤ t := by
  unfold count due
  split
  · omega
  · rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le c.positive]
    omega

/-- Number of events strictly before a tick, including a possible event at zero. -/
def before (t : Nat) := if t = 0 then 0 else c.count (t-1)

theorem lt_before (i t : Nat) : i < c.before t ↔ c.due i < t := by
  cases t with
  | zero => simp [before]
  | succ t => simp [before,lt_count,Nat.lt_succ_iff]

/-- Event indices in a half-open window. Skip earlier events by division. -/
def indices (w : Window) :=
  List.range' (c.before w.start) (c.before w.stop - c.before w.start)

theorem mem_indices (w : Window) (i : Nat) :
    i ∈ c.indices w ↔ w.active (c.due i) := by
  simp only [indices,List.mem_range',Nat.one_mul,Window.active,Bool.and_eq_true,decide_eq_true_eq]
  have := c.lt_before i w.start
  have := c.lt_before i w.stop
  constructor
  · rintro ⟨j,lt,eq⟩
    omega
  · intro h
    exact ⟨i - c.before w.start,by omega,by omega⟩

end Cycle

namespace Cadence

/-- Tracks share a period. Each track has its own first event. -/
structure Timing (K : Type) where
  period : Nat
  first : K → Nat
  positive : 0 < period := by decide

variable {K Id : Type}

namespace Timing
variable (timing : Timing K)

def cycle (k : K) : Cycle := ⟨timing.first k,timing.period,timing.positive⟩

variable [DecidableEq K]

/-- Emit each track once per occurrence, ordered by time. Ties follow
the first appearance of the track in keys. Each index starts at zero. -/
def events (keys : List K) (w : Window) : Timeline Nat (K × Nat) :=
  let raw := keys.eraseDups.flatMap fun k =>
    let c := timing.cycle k
    (c.indices w).map fun i => (⟨c.due i,k,i⟩ : Timed Nat (K × Nat))
  raw.mergeSort fun a b => a.atTime ≤ b.atTime

theorem mem_events (keys : List K) (w : Window) (k : K) (i t : Nat) :
    ⟨t,k,i⟩ ∈ timing.events keys w ↔
      k ∈ keys ∧ t = (timing.cycle k).due i ∧ w.active t := by
  simp [events,List.mem_mergeSort,List.mem_flatMap,List.mem_map,Cycle.mem_indices]
  grind

theorem events_ordered (keys : List K) (w : Window) :
    (timing.events keys w).Pairwise fun a b => a.atTime ≤ b.atTime := by
  exact (List.pairwise_mergeSort (le := fun a b : Timed Nat (K × Nat) => a.atTime ≤ b.atTime)
    (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)

theorem events_unique (keys : List K) (w : Window) :
    ((timing.events keys w).map Timed.event).Nodup := by
  unfold events
  dsimp only
  rw [((List.mergeSort_perm _ _).map Timed.event).nodup_iff,List.map_flatMap]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    rw [List.map_map,List.pairwise_map]
    have nd : ((timing.cycle k).indices w).Nodup := List.nodup_range'
    exact nd.imp (by simp)
  · apply (eraseDups_nodup keys).imp
    intro a b ne x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_,⟨i,_,rfl⟩,rfl⟩ := hx
    obtain ⟨_,⟨j,_,rfl⟩,rfl⟩ := hy
    simp [ne]

end Timing

/-- Only listed keys contribute constraints. Repeated keys name the same track. -/
structure Tracks (K Id : Type) where
  keys : List K
  schedule : K → Schedule Id

namespace Tracks
variable (tracks : Tracks K Id)

def Fits (timing : Timing K) :=
  ∀ k ∈ tracks.keys, (tracks.schedule k).Fits (timing.first k) timing.period

/-- Keep the key on each projected range for conflict reports. -/
def limits : List (Band K) :=
  tracks.keys.map fun k =>
    let b := (tracks.schedule k).periods
    ⟨b.label,b.first,b.stop,k⟩

def periods : Band Unit :=
  tracks.limits.foldl Band.intersect ⟨"",1,none,()⟩

theorem periods_iff (p : Nat) : tracks.periods.accepts p ↔
    0 < p ∧ ∀ k ∈ tracks.keys, ∃ d, (tracks.schedule k).Fits d p := by
  rw [periods,Band.fold_accepts]
  simp only [limits,List.forall_mem_map,← Schedule.periods_iff]
  have base : (⟨"",1,none,()⟩ : Band Unit).accepts p ↔ 0 < p := by
    simp [Band.accepts]; omega
  exact and_congr base Iff.rfl

private def starts (target : K → Nat) (p : Nat) (k : K) :=
  (((tracks.schedule k).delays p).closest? (target k)).getD (target k)

private theorem starts_spec (target : K → Nat) {p : Nat} (ok : tracks.periods.accepts p)
    {k : K} (mem : k ∈ tracks.keys) :
    let start := tracks.starts target p k
    (tracks.schedule k).Fits start p ∧
      ∀ d, (tracks.schedule k).Fits d p → d ≠ start →
        (start-target k)+(target k-start) < (d-target k)+(target k-d) := by
  obtain ⟨d,hd⟩ := ((tracks.periods_iff p).mp ok).2 k mem
  have best := ((tracks.schedule k).delays p).closest?_spec (target k)
  unfold starts
  cases h : ((tracks.schedule k).delays p).closest? (target k) <;> rw [h] at best
  · exact (best d (((tracks.schedule k).delays_iff d p).mpr hd)).elim
  next n =>
    exact ⟨((tracks.schedule k).delays_iff n p).mp best.1,
      fun i hi => best.2 i (((tracks.schedule k).delays_iff i p).mpr hi)⟩

/-- Choose the nearest shared period, then the nearest first tick on each track. -/
def fit (target : K → Nat) (period : Nat) : Option (Timing K) := do
  let p ← tracks.periods.closest? period
  if h : 0 < p then some ⟨p,tracks.starts target p,h⟩ else none

theorem fit_spec (target : K → Nat) (period : Nat) :
    match tracks.fit target period with
    | none => ∀ t, ¬ tracks.Fits t
    | some best => tracks.Fits best ∧ ∀ t, tracks.Fits t →
        (t.period ≠ best.period →
          (best.period-period)+(period-best.period) < (t.period-period)+(period-t.period)) ∧
        (t.period = best.period → ∀ k ∈ tracks.keys, t.first k ≠ best.first k →
          (best.first k-target k)+(target k-best.first k) <
            (t.first k-target k)+(target k-t.first k)) := by
  have feasible (t) (h : tracks.Fits t) : tracks.periods.accepts t.period :=
    (tracks.periods_iff _).mpr ⟨t.positive,fun k m => ⟨_,h k m⟩⟩
  have spec := tracks.periods.closest?_spec period
  unfold fit
  cases h : tracks.periods.closest? period <;> rw [h] at spec
  · exact fun t ok => spec _ (feasible t ok)
  next p =>
    have pos := ((tracks.periods_iff p).mp spec.1).1
    dsimp only [Bind.bind,Option.bind]
    rw [dite_eq_left pos]
    refine ⟨fun k m => (tracks.starts_spec target spec.1 m).1,?_⟩
    intro t ok
    refine ⟨spec.2 _ (feasible t ok),?_⟩
    intro same k m
    change t.period = p at same
    exact (tracks.starts_spec target spec.1 m).2 _ (same ▸ ok k m)

/-- Return two tracks that cannot share a period. A track with no
valid timing may appear twice. -/
def conflict : Option (K × K) :=
  (Band.conflict tracks.limits).map fun (a,b) => (a.output,b.output)

theorem conflict_spec :
    match tracks.conflict with
    | none => ∃ t, tracks.Fits t
    | some (a,b) => a ∈ tracks.keys ∧ b ∈ tracks.keys ∧
        ∀ p x y, ¬ ((tracks.schedule a).Fits x p ∧ (tracks.schedule b).Fits y p) := by
  have spec := Band.conflict_spec tracks.limits
  unfold conflict
  cases h : Band.conflict tracks.limits <;> rw [h] at spec
  · obtain ⟨n,all⟩ := spec
    have feasible : tracks.periods.accepts (max 1 n) := by
      rw [periods,Band.fold_accepts]
      refine ⟨by simp [Band.accepts]; omega,?_⟩
      intro r mem
      have ok := all r mem
      obtain ⟨k,m,rfl⟩ := List.mem_map.mp mem
      have h : (tracks.schedule k).periods.accepts n := ok
      obtain ⟨d,fit⟩ := ((tracks.schedule k).periods_iff n).mp h
      rwa [Nat.max_eq_right fit.2.1]
    exact ⟨⟨_,tracks.starts (fun _ => 1) (max 1 n),((tracks.periods_iff _).mp feasible).1⟩,
      fun k m => (tracks.starts_spec (fun _ => 1) feasible m).1⟩
  next pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨ha,hb,no⟩ := spec
    obtain ⟨ka,ma,rfl⟩ := List.mem_map.mp ha
    obtain ⟨kb,mb,rfl⟩ := List.mem_map.mp hb
    exact ⟨ma,mb,fun p x y h => no p ⟨((tracks.schedule ka).periods_iff p).mpr ⟨x,h.1⟩,
      ((tracks.schedule kb).periods_iff p).mpr ⟨y,h.2⟩⟩⟩

end Tracks
end Cadence
end Gamelib
