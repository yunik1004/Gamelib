import Gamelib.Time.Capacity
import Gamelib.Time.Spacetime

namespace Gamelib.Particle

/-- Emit a burst at the start, then accumulate a fixed fraction per tick
for `duration` ticks, including the start tick. Each birth has the same lifetime. -/
structure Emitter (I : Type) where
  id : I
  start : Nat
  lifetime : Nat
  positive : 0 < lifetime := by decide
  burst : Nat := 0
  duration : Nat := 0
  count : Nat := 0
  period : Nat := 1
  valid : 0 < period := by decide
  phase : Nat := 0
  deriving Repr

/-- All particles born from one emitter at a single tick share a booking. -/
structure Batch (I : Type) where
  source : I
  count : Nat
  deriving Repr, DecidableEq

variable {I : Type}

def budget (limit : Nat) (cost : I → Nat) : Capacity (Batch I) :=
  ⟨limit,fun b => cost b.source * b.count⟩

private theorem append_load (c : Capacity (Batch I)) (a b : List (Booking Unit (Batch I)))
    (t : Nat) : c.loadAt () (a ++ b) t = c.loadAt () a t + c.loadAt () b t := by
  simp [Capacity.loadAt,Capacity.load,Capacity.activeAt,List.sum_append]

namespace Emitter
variable (e : Emitter I)

/-- Total births strictly before a tick. Phase is the initial remainder
in units of the denominator, reduced modulo the period. -/
def birthsBefore (tick : Nat) : Nat :=
  if e.start < tick then
    e.burst + (min e.duration (tick-e.start) * e.count + e.phase % e.period) / e.period
  else 0

theorem birthsBefore_mono {a b : Nat} (le : a ≤ b) : e.birthsBefore a ≤ e.birthsBefore b := by
  unfold birthsBefore
  split
  · rw [ite_eq_left (show e.start < b by omega)]
    exact Nat.add_le_add_left (Nat.div_le_div_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right e.count (by omega)) _)) _
  · exact Nat.zero_le _

def births (t : Nat) := e.birthsBefore (t+1) - e.birthsBefore t

/-- Expirations at tick t free capacity before that tick's births. -/
def live (t : Nat) := e.birthsBefore (t+1) - e.birthsBefore (t+1-e.lifetime)

private def liveBefore (t cut : Nat) :=
  e.birthsBefore (min cut (t+1)) - e.birthsBefore (min cut (t+1-e.lifetime))

private theorem liveBefore_mono (t : Nat) {a b : Nat} (le : a ≤ b) :
    e.liveBefore t a ≤ e.liveBefore t b := by
  unfold liveBefore
  by_cases early : a ≤ t+1-e.lifetime
  · rw [Nat.min_eq_left early,Nat.min_eq_left (show a ≤ t+1 by omega)]
    omega
  rw [Nat.min_eq_right (show t+1-e.lifetime ≤ a by omega),
    Nat.min_eq_right (show t+1-e.lifetime ≤ b by omega)]
  exact Nat.sub_le_sub_right (e.birthsBefore_mono (by omega)) _

private theorem liveBefore_step (t a : Nat) :
    e.liveBefore t (a+1) - e.liveBefore t a =
      if a ≤ t ∧ t < a + e.lifetime then e.births a else 0 := by
  unfold liveBefore births
  split
  · have h := e.birthsBefore_mono (show t+1-e.lifetime ≤ a by omega)
    rw [Nat.min_eq_left (show a+1 ≤ t+1 by omega),
      Nat.min_eq_left (show a ≤ t+1 by omega),
      Nat.min_eq_right (show t+1-e.lifetime ≤ a+1 by omega),
      Nat.min_eq_right (show t+1-e.lifetime ≤ a by omega)]
    omega
  · by_cases past : t < a
    · rw [Nat.min_eq_right (show t+1 ≤ a+1 by omega),
        Nat.min_eq_right (show t+1 ≤ a by omega),
        Nat.min_eq_right (show t+1-e.lifetime ≤ a+1 by omega),
        Nat.min_eq_right (show t+1-e.lifetime ≤ a by omega)]
      omega
    · rw [Nat.min_eq_left (show a+1 ≤ t+1 by omega),
        Nat.min_eq_left (show a ≤ t+1 by omega),
        Nat.min_eq_left (show a+1 ≤ t+1-e.lifetime by omega),
        Nat.min_eq_left (show a ≤ t+1-e.lifetime by omega)]
      omega

-- Split only spans containing births. Large gaps and large bursts stay compact.
private def build (lo size : Nat) : List (Booking Unit (Batch I)) :=
  if e.birthsBefore lo == e.birthsBefore (lo+size) then []
  else if size ≤ 1 then
    [⟨(),⟨e.id,e.births lo⟩,⟨lo,lo+e.lifetime,by have := e.positive; omega⟩⟩]
  else
    let m := size/2
    build lo m ++ build (lo+m) (size-m)
termination_by size
decreasing_by all_goals omega

/-- The single booking born at this tick, if any. -/
def batchAt (t : Nat) : Option (Booking Unit (Batch I)) :=
  if e.births t = 0 then none
  else some ⟨(),⟨e.id,e.births t⟩,⟨t,t+e.lifetime,by have := e.positive; omega⟩⟩

private theorem build_eq (lo size : Nat) :
    e.build lo size = (List.range' lo size).filterMap e.batchAt := by
  rw [build]
  split
  · rename_i same
    simp only [beq_iff_eq] at same
    symm
    apply List.filterMap_eq_nil_iff.mpr
    intro t mem
    obtain ⟨i,lt,eq⟩ := List.mem_range'.mp mem
    simp only [Nat.one_mul] at eq
    have := e.birthsBefore_mono (show lo ≤ t by omega)
    have := e.birthsBefore_mono (show t+1 ≤ lo+size by omega)
    have no : e.births t = 0 := by unfold births; omega
    simp [batchAt,no]
  split
  · rename_i different _
    have : size = 1 := by cases size <;> simp_all
    subst size
    simp only [beq_iff_eq] at different
    have := e.birthsBefore_mono (show lo ≤ lo+1 by omega)
    have yes : e.births lo ≠ 0 := by unfold births; omega
    simp [List.range',batchAt,yes]
  · dsimp only
    rw [build_eq,build_eq,← List.filterMap_append,List.range'_append_1,
      show size/2 + (size-size/2) = size by omega]
termination_by size
decreasing_by all_goals omega

private theorem build_load (limit : Nat) (cost : I → Nat) (t lo size : Nat) :
    (budget limit cost).loadAt () (e.build lo size) t =
      cost e.id * (e.liveBefore t (lo+size) - e.liveBefore t lo) := by
  rw [build_eq]
  induction size generalizing lo with
  | zero => simp [Capacity.loadAt,Capacity.load,Capacity.activeAt]
  | succ n ih =>
    have single : (budget limit cost).loadAt () (e.batchAt lo).toList t =
        cost e.id * (e.liveBefore t (lo+1) - e.liveBefore t lo) := by
      rw [liveBefore_step]
      by_cases zero : e.births lo = 0
      · simp [batchAt,zero,Capacity.loadAt,Capacity.activeAt,Capacity.load]
      by_cases h : lo ≤ t ∧ t < lo + e.lifetime <;>
        simp [batchAt,zero,budget,Capacity.loadAt,Capacity.activeAt,Capacity.load,Window.active,h]
    have rejoin (xs : List Nat) : (lo :: xs).filterMap e.batchAt =
        (e.batchAt lo).toList ++ xs.filterMap e.batchAt := by
      rw [List.filterMap_cons]
      cases e.batchAt lo <;> rfl
    rw [List.range'_succ]
    rw [rejoin,append_load,single,ih,show lo+1+n = lo+(n+1) by omega,← Nat.mul_add]
    have := e.liveBefore_mono t (show lo ≤ lo+1 by omega)
    have := e.liveBefore_mono t (show lo+1 ≤ lo+(n+1) by omega)
    congr 1
    omega

/-- One half-open booking per nonempty birth tick, including a burst
even when the continuous emission duration is zero. -/
def bookings := e.build e.start (max 1 e.duration)

/-- Sparse compilation preserves the order and contents of a tick-by-tick scan. -/
theorem bookings_eq :
    e.bookings = (List.range' e.start (max 1 e.duration)).filterMap e.batchAt :=
  e.build_eq _ _

private theorem capped (t : Nat) :
    e.birthsBefore (min (e.start + max 1 e.duration) t) = e.birthsBefore t := by
  by_cases small : t ≤ e.start + max 1 e.duration
  · rw [Nat.min_eq_right small]
  rw [Nat.min_eq_left (by omega)]
  simp only [birthsBefore,show e.start < t by omega,
    show e.start < e.start + max 1 e.duration by omega,↓reduceIte,
    Nat.min_eq_left (show e.duration ≤ t-e.start by omega),
    Nat.min_eq_left (show e.duration ≤ e.start + max 1 e.duration - e.start by omega)]

theorem bookings_load (limit : Nat) (cost : I → Nat) (t : Nat) :
    (budget limit cost).loadAt () e.bookings t = cost e.id * e.live t := by
  have early (n : Nat) : e.birthsBefore (min e.start n) = 0 := by
    simp [birthsBefore,Nat.not_lt_of_ge (Nat.min_le_left e.start n)]
  rw [bookings,build_load]
  simp only [liveBefore,capped,early,Nat.sub_zero,live]

end Emitter

variable (effects : List (Emitter I)) (cost : I → Nat)

/-- Combine emitters on the same particle budget. Repeated IDs contribute
separately and use the same per-particle cost. -/
def schedule := effects.flatMap Emitter.bookings

/-- Sample one tick without building the schedule. -/
def loadAt (tick : Nat) :=
  (effects.map fun e => cost e.id * e.live tick).sum

theorem schedule_load (limit tick : Nat) :
    (budget limit cost).loadAt () (schedule effects) tick = loadAt effects cost tick := by
  induction effects with
  | nil => rfl
  | cons e es ih =>
    simp only [schedule,List.flatMap_cons,append_load,Emitter.bookings_load] at *
    rw [ih]
    rfl

/-- Earliest peak time and weighted particle count. An empty scene peaks at zero. -/
def peak : Nat × Nat :=
  let tick := (budget 0 cost).peakTime () (schedule effects)
  (tick,loadAt effects cost tick)

theorem peak_spec (tick : Nat) :
    loadAt effects cost tick ≤ (peak effects cost).2 ∧
      (loadAt effects cost tick = (peak effects cost).2 → (peak effects cost).1 ≤ tick) := by
  have h := (budget 0 cost).peak_spec () (schedule effects) tick
  simp only [Capacity.peak,schedule_load] at h
  exact h

theorem peak_le_iff (limit : Nat) :
    (peak effects cost).2 ≤ limit ↔ ∀ t, loadAt effects cost t ≤ limit :=
  ⟨fun bound t => Nat.le_trans (peak_spec effects cost t).1 bound,
    fun ok => ok (peak effects cost).1⟩

/-- Earliest tick strictly exceeding the budget. -/
def firstOverload (limit : Nat) :=
  Capacity.firstFailure? () (schedule effects) fun bs => (budget limit cost).load bs ≤ limit

theorem firstOverload_spec (limit : Nat) :
    match firstOverload effects cost limit with
    | none => ∀ t, loadAt effects cost t ≤ limit
    | some t => limit < loadAt effects cost t ∧ ∀ u < t, loadAt effects cost u ≤ limit := by
  have h := Capacity.firstFailure_spec () (schedule effects)
    (fun bs => decide ((budget limit cost).load bs ≤ limit))
  unfold firstOverload
  split <;> rename_i hit <;> rw [hit] at h <;>
    simpa [← schedule_load effects cost limit,Capacity.loadAt] using h

namespace Emitter
variable (e : Emitter I)

/-- Interpret the start tick as a delay from an event. -/
def shift (offset : Nat) := { e with start := offset + e.start }

theorem shift_birthsBefore (offset t : Nat) :
    (e.shift offset).birthsBefore t = e.birthsBefore (t-offset) := by
  simp only [shift, birthsBefore, show t-(offset+e.start) = t-offset-e.start by omega]
  split <;> split <;> first | rfl | omega

theorem shift_live (offset t : Nat) :
    (e.shift offset).live t = if t < offset then 0 else e.live (t-offset) := by
  simp only [live, shift_birthsBefore, show (e.shift offset).lifetime = e.lifetime from rfl]
  split
  · rw [show t+1-offset = 0 by omega, show t+1-e.lifetime-offset = 0 by omega]
    simp
  · rw [show t+1-offset = t-offset+1 by omega,
        show t+1-e.lifetime-offset = t-offset+1-e.lifetime by omega]

/-- Suppress births at and after the cut. Existing particles keep their lifetime. -/
def stopAt (cut : Nat) : Emitter I :=
  { e with burst := if e.start < cut then e.burst else 0
           duration := min e.duration (cut-e.start) }

theorem stopAt_birthsBefore (cut t : Nat) :
    (e.stopAt cut).birthsBefore t = e.birthsBefore (min cut t) := by
  simp only [stopAt, birthsBefore]
  by_cases h : e.start < cut
  · rw [ite_eq_left h, show min (min e.duration (cut-e.start)) (t-e.start) =
        min e.duration (min cut t-e.start) by omega]
    simp only [show e.start < min cut t ↔ e.start < t by omega]
    rfl
  · simp [h, show cut-e.start = 0 by omega, show ¬e.start < min cut t by omega,
      Nat.div_eq_of_lt (Nat.mod_lt e.phase e.valid)]

theorem stopAt_births (cut t : Nat) :
    (e.stopAt cut).births t = if t < cut then e.births t else 0 := by
  simp only [births, stopAt_birthsBefore]
  split
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), Nat.sub_self]

theorem stopAt_live (cut t : Nat) :
    (e.stopAt cut).live t = e.birthsBefore (min cut (t+1)) -
      e.birthsBefore (min cut (t+1-e.lifetime)) := by
  rw [live, stopAt_birthsBefore, stopAt_birthsBefore]; rfl

theorem stopAt_live_le (cut t : Nat) : (e.stopAt cut).live t ≤ e.live t := by
  rw [stopAt_live]
  exact Nat.le_trans (e.liveBefore_mono t (show cut ≤ max cut (t+1) by omega)) (by
    unfold liveBefore live
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; exact Nat.le_refl _)

end Emitter

variable {E : Type} (templates : E → List (Emitter I)) (events : Timeline Nat E)

/-- Instantiate each cue in input order, including simultaneous repeats. -/
def trigger :=
  events.flatMap fun x => (templates x.event).map fun e => e.shift x.atTime

theorem trigger_append (more : Timeline Nat E) :
    trigger templates (events ++ more) = trigger templates events ++ trigger templates more := by
  simp [trigger]

/-- Drop pending starts and stop active streams at the exclusive cut. -/
def stopAt (cut : Nat) :=
  (effects.filter fun e => e.start < cut).map fun e => e.stopAt cut

theorem loadAt_trigger (t : Nat) :
    loadAt (trigger templates events) cost t =
      (events.map fun x => if t < x.atTime then 0
        else loadAt (templates x.event) cost (t-x.atTime)).sum := by
  induction events with
  | nil => rfl
  | cons x xs ih =>
    simp only [trigger, loadAt, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at *
    rw [ih]
    simp only [List.map_map, Function.comp_def, Emitter.shift_live]
    by_cases h : t < x.atTime <;> simp [h, Emitter.shift, List.map_const', List.sum_replicate_nat]

theorem loadAt_stopAt (cut t : Nat) :
    loadAt (stopAt effects cut) cost t ≤ loadAt effects cost t ∧
    (t < cut → loadAt (stopAt effects cut) cost t = loadAt effects cost t) := by
  induction effects with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | cons e es ih =>
    by_cases started : e.start < cut
    · have cons : stopAt (e :: es) cut = e.stopAt cut :: stopAt es cut := by
        simp [stopAt, started]
      rw [cons]
      simp only [loadAt, List.map_cons, List.sum_cons] at *
      refine ⟨Nat.add_le_add (Nat.mul_le_mul_left _ (e.stopAt_live_le cut t)) ih.1, ?_⟩
      intro early
      rw [ih.2 early, Emitter.stopAt_live, Nat.min_eq_right (by omega),
        Nat.min_eq_right (by omega)]
      rfl
    · have drop : stopAt (e :: es) cut = stopAt es cut := by simp [stopAt, started]
      rw [drop]
      simp only [loadAt, List.map_cons, List.sum_cons] at *
      refine ⟨Nat.le_trans ih.1 (Nat.le_add_left _ _), ?_⟩
      intro early
      have zero : e.live t = 0 := by
        simp [Emitter.live, Emitter.birthsBefore, show ¬e.start < t+1 by omega,
          show ¬e.start < t+1-e.lifetime by omega]
      simp [ih.2 early, zero]

/-- Number of births over the entire emitter, including the initial burst. -/
def Emitter.total (e : Emitter I) := e.birthsBefore (e.start + max 1 e.duration)

theorem Emitter.birthsBefore_le_total (e : Emitter I) (t : Nat) : e.birthsBefore t ≤ e.total := by
  rw [← e.capped t]
  exact e.birthsBefore_mono (Nat.min_le_left _ _)

/-- Exclusive bound on birth ticks. Ignore a long stream if it adds no later births. -/
def Emitter.birthStop (e : Emitter I) :=
  if e.birthsBefore (e.start+1) = e.total then e.start+1 else e.start + max 1 e.duration

theorem Emitter.birthsBefore_eq_total (e : Emitter I) {t : Nat}
    (done : e.birthStop ≤ t) : e.birthsBefore t = e.total := by
  have last : e.birthsBefore e.birthStop = e.total := by
    unfold birthStop
    split
    · assumption
    · rfl
  have low := e.birthsBefore_mono done
  have high := e.birthsBefore_le_total t
  omega

theorem Emitter.live_expired (e : Emitter I) (t : Nat)
    (done : e.birthStop ≤ t+1-e.lifetime) : e.live t = 0 := by
  rw [live, e.birthsBefore_eq_total done, e.birthsBefore_eq_total (by omega), Nat.sub_self]

theorem Emitter.stopAt_live_zero (e : Emitter I) (cut t : Nat)
    (inactive : min cut (t+1) ≤ e.start ∨ cut ≤ t+1-e.lifetime) :
    (e.stopAt cut).live t = 0 := by
  rw [stopAt_live]
  rcases inactive with early | late
  · simp [birthsBefore, show ¬e.start < min cut (t+1) by omega,
      show ¬e.start < min cut (t+1-e.lifetime) by omega]
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left late, Nat.sub_self]

theorem loadAt_stopAt_eq (cut t : Nat) :
    loadAt (stopAt effects cut) cost t =
      (effects.map fun e => cost e.id * (e.stopAt cut).live t).sum := by
  induction effects with
  | nil => rfl
  | cons e es ih =>
    by_cases started : e.start < cut
    · rw [show stopAt (e :: es) cut = e.stopAt cut :: stopAt es cut by simp [stopAt, started]]
      simp only [loadAt, List.map_cons, List.sum_cons] at *
      rw [ih]
      rfl
    · rw [show stopAt (e :: es) cut = stopAt es cut by simp [stopAt, started]]
      simp [ih, e.stopAt_live_zero cut t (Or.inl (by omega))]

end Gamelib.Particle
