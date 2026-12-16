import Gamelib.Core.Foundation
import Gamelib.Time.Spacetime

namespace Gamelib

/-- Constant tempo with a signed tick offset for beat zero. Beats are zero-based. -/
structure Tempo where
  bpm : Rat
  ticksPerMinute : Nat
  origin : Rat := 0
  positive : 0 < bpm := by first | decide | grind
  resolution : 0 < ticksPerMinute := by decide
  deriving Repr

namespace Tempo
variable (m : Tempo)

/-- Validate tempo and clock resolution from a chart. -/
def ofBpm? (bpm : Rat) (ticksPerMinute : Nat) (origin : Rat := 0) : Option Tempo :=
  if hb : 0 < bpm then
    if ht : 0 < ticksPerMinute then some ⟨bpm,ticksPerMinute,origin,hb,ht⟩ else none
  else none

/-- Closed target in beats with equal early and late tolerance. -/
def around (center radius : Rat) (h : 0 ≤ radius := by grind) : Interval Rat :=
  ⟨center - radius, center + radius, by grind⟩

def ticksPerBeat : Rat := (m.ticksPerMinute : Rat) / m.bpm

theorem ticksPerBeat_pos : 0 < m.ticksPerBeat := by
  rw [ticksPerBeat, Rat.lt_div_iff m.positive, Rat.zero_mul]
  exact Rat.natCast_pos.mpr m.resolution

def timeAt (beat : Rat) : Rat := m.origin + beat * m.ticksPerBeat

def beatAt (tick : Nat) : Rat := ((tick : Rat) - m.origin) / m.ticksPerBeat

end Tempo

/-- Exact conversion between continuous beat positions and signed clock ticks. -/
structure TempoMap where
  ticksPerMinute : Nat
  resolution : 0 < ticksPerMinute
  timeAt : Rat → Rat
  beatAtTime : Rat → Rat
  before : ∀ b t, timeAt b ≤ t ↔ b ≤ beatAtTime t
  afterTime : ∀ b t, t ≤ timeAt b ↔ beatAtTime t ≤ b

def Tempo.toMap (m : Tempo) : TempoMap where
  ticksPerMinute := m.ticksPerMinute
  resolution := m.resolution
  timeAt := m.timeAt
  beatAtTime t := (t - m.origin) / m.ticksPerBeat
  before b t := by
    rw [Tempo.timeAt, ← Rat.not_lt (a := (t - m.origin) / m.ticksPerBeat),
      Rat.div_lt_iff m.ticksPerBeat_pos, Rat.not_lt]
    grind
  afterTime b t := by
    rw [Tempo.timeAt, ← Rat.not_lt (a := b), Rat.lt_div_iff m.ticksPerBeat_pos, Rat.not_lt]
    grind

namespace TempoMap
variable (m : TempoMap)

def beatAt (tick : Nat) := m.beatAtTime tick

@[simp] theorem beatAtTime_timeAt (b : Rat) : m.beatAtTime (m.timeAt b) = b := by
  exact Rat.le_antisymm ((m.afterTime ..).mp Rat.le_refl) ((m.before ..).mp Rat.le_refl)

@[simp] theorem timeAt_beatAtTime (t : Rat) : m.timeAt (m.beatAtTime t) = t := by
  exact Rat.le_antisymm ((m.before ..).mpr Rat.le_refl) ((m.afterTime ..).mpr Rat.le_refl)

theorem timeAt_le_iff (a b : Rat) : m.timeAt a ≤ m.timeAt b ↔ a ≤ b := by
  rw [m.before, beatAtTime_timeAt]

private def splice (b : Rat) (next : TempoMap) (same : next.timeAt b = m.timeAt b) :
    TempoMap where
  ticksPerMinute := m.ticksPerMinute
  resolution := m.resolution
  timeAt x := if x ≤ b then m.timeAt x else next.timeAt x
  beatAtTime := let atB := m.timeAt b
                fun t => if t ≤ atB then m.beatAtTime t else next.beatAtTime t
  before x t := by
    have ha := m.afterTime b t
    have hb := next.afterTime b t
    have hx := m.timeAt_le_iff x b
    have hy := next.timeAt_le_iff x b
    dsimp only
    split <;> split
    · exact m.before x t
    · grind
    · grind
    · exact next.before x t
  afterTime x t := by
    have ha := m.afterTime b t
    have hb := next.afterTime b t
    have hx := m.timeAt_le_iff x b
    have hy := next.timeAt_le_iff x b
    dsimp only
    split <;> split
    · exact m.afterTime x t
    · grind
    · grind
    · exact next.afterTime x t

private def startAt (b bpm : Rat) (positive : 0 < bpm) : TempoMap :=
  let period := (m.ticksPerMinute : Rat) / bpm
  let next : Tempo := ⟨bpm,m.ticksPerMinute,m.timeAt b - b * period,positive,m.resolution⟩
  next.toMap

/-- Replace the tempo after beat b, preserving its exact time and all earlier beats. -/
def change (b bpm : Rat) (positive : 0 < bpm := by first | decide | grind) : TempoMap :=
  m.splice b (m.startAt b bpm positive) (by
    simp only [startAt,Tempo.toMap,Tempo.timeAt,Tempo.ticksPerBeat]
    grind)

theorem change_before (b bpm : Rat) (positive : 0 < bpm) {x : Rat} (h : x ≤ b) :
    (m.change b bpm positive).timeAt x = m.timeAt x := by
  simp only [change, splice, ite_eq_left h]

theorem change_after (b bpm : Rat) (positive : 0 < bpm) {x : Rat} (h : b ≤ x) :
    (m.change b bpm positive).timeAt x = m.timeAt b + (x-b) * (m.ticksPerMinute / bpm) := by
  simp only [change, splice, startAt, Tempo.toMap, Tempo.timeAt, Tempo.ticksPerBeat]
  split <;> grind

/-- Earliest nonnegative tick at or after the requested beat. -/
def due (beat : Rat) := (m.timeAt beat).ceil.toNat

theorem due_le_iff (beat : Rat) (t : Nat) : m.due beat ≤ t ↔ beat ≤ m.beatAt t := by
  rw [due, Int.toNat_le, Rat.ceil_le_iff, Rat.intCast_natCast, m.before, beatAt]

theorem le_floor_timeAt_iff (beat : Rat) (t : Nat) :
    (t : Int) ≤ (m.timeAt beat).floor ↔ m.beatAt t ≤ beat := by
  rw [Rat.le_floor_iff, Rat.intCast_natCast, m.afterTime, beatAt]

/-- Round both endpoints inward. A closed beat span can contain no input tick. -/
def window? (span : Interval Rat) : Option (Interval Nat) :=
  let lo := m.due span.first
  let hi := (m.timeAt span.last).floor
  if h : (lo : Int) ≤ hi then some ⟨lo,hi.toNat,by omega⟩ else none

theorem window_iff (span : Interval Rat) (t : Nat) :
    (∃ w, m.window? span = some w ∧ w.contains t) ↔ span.contains (m.beatAt t) := by
  simp only [Interval.contains, ← m.due_le_iff, ← m.le_floor_timeAt_iff, window?]
  split
  · constructor
    · rintro ⟨w, hw, mem⟩
      cases hw
      dsimp only at mem
      omega
    · intro h
      refine ⟨_, rfl, ?_⟩
      dsimp only
      omega
  · simp
    omega

theorem window_none_iff (span : Interval Rat) :
    m.window? span = none ↔ ∀ t, ¬ span.contains (m.beatAt t) := by
  simp only [← m.window_iff]
  cases m.window? span with
  | none => simp
  | some w =>
    have mem : w.contains w.first := ⟨Nat.le_refl _,w.ordered⟩
    simp [show ∃ t, w.contains t from ⟨_,mem⟩]

private abbrev Row := Timed Rat Rat

private def earlier (a b : Row) := decide (a.atTime ≤ b.atTime)

private theorem orderedRows (changes : List Row) :
    (changes.mergeSort earlier).Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  (List.pairwise_mergeSort (le := earlier)
    (by simp [earlier]; intros; grind) (by simp [earlier]; intros; grind) changes).imp
    (fun h => of_decide_eq_true h)

private theorem stable (xs : List Row) (b : Rat) :
    (xs.mergeSort earlier).filter (·.atTime == b) = xs.filter (·.atTime == b) := by
  let keep := fun e : Row => e.atTime == b
  have same : (xs.filter keep).Pairwise (fun a c => earlier a c = true) := by
    apply List.pairwise_of_forall_sublist
    intro a c sub
    have left := sub.subset (show a ∈ [a,c] by simp)
    have right := sub.subset (show c ∈ [a,c] by simp)
    simp [keep,earlier] at left right ⊢
    grind
  have sub := List.sublist_mergeSort (le := earlier)
    (by simp [earlier]; intros; grind) (by simp [earlier]; intros; grind)
    same (List.filter_sublist (l := xs))
  have filtered := sub.filter keep
  rw [List.filter_eq_self.mpr (fun a h => (List.mem_filter.mp h).2)] at filtered
  exact (filtered.eq_of_length ((List.mergeSort_perm xs earlier).filter keep).length_eq.symm).symm

private def applyRow (acc : TempoMap) (e : Row) :=
  if h : 0 < e.event then acc.change e.atTime e.event h else acc

private theorem fold_clock (xs : List Row) :
    (xs.foldl applyRow m).ticksPerMinute = m.ticksPerMinute := by
  induction xs generalizing m with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    unfold applyRow
    split <;> rfl

private theorem fold_before (xs : List Row) (x : Rat) (h : ∀ e ∈ xs, x ≤ e.atTime) :
    (xs.foldl applyRow m).timeAt x = m.timeAt x := by
  induction xs generalizing m with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih _ (fun d mem => h d (by simp [mem]))]
    unfold applyRow
    split
    · exact change_before _ _ _ _ (h e (by simp))
    · rfl

private theorem fold_segment (xs : List Row) (b bpm x : Rat)
    (pos : 0 < bpm) (le : b ≤ x)
    (last : (xs.filter (·.atTime == b)).getLast? = some ⟨b,bpm⟩)
    (gap : ∀ d ∈ xs, b < d.atTime → x ≤ d.atTime)
    (sorted : xs.Pairwise (fun a c => a.atTime ≤ c.atTime)) :
    (xs.foldl applyRow m).timeAt x =
      (xs.foldl applyRow m).timeAt b + (x-b) * (m.ticksPerMinute / bpm) := by
  suffices aux : ∀ ys : List Row, ys.reverse = xs →
      (xs.foldl applyRow m).timeAt x =
        (xs.foldl applyRow m).timeAt b + (x-b) * (m.ticksPerMinute / bpm) from
    aux xs.reverse (by simp)
  intro ys
  induction ys generalizing xs with
  | nil => intro h; subst xs; simp at last
  | cons e es ih =>
    intro h
    subst xs
    rw [List.reverse_cons] at *
    obtain ⟨ord,_,before⟩ := List.pairwise_append.mp sorted
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    by_cases eq : e.atTime = b
    · simp [eq] at last
      subst e
      simp only [applyRow,dite_eq_left pos,change_after _ _ _ _ le,
        change_before _ _ _ _ (Rat.le_refl (a := b)),fold_clock]
    · rw [List.filter_append,show [e].filter (·.atTime == b) = [] by simp [eq],
        List.append_nil] at last
      have hx : x ≤ e.atTime := by
        have mem := List.mem_of_getLast? last
        have hb := before _ (List.mem_filter.mp mem).1 e (by simp)
        exact gap e (by simp) (by dsimp at hb; grind)
      have prev := ih _ last (fun d mem => gap d (by simp [mem])) ord rfl
      unfold applyRow
      split
      · rw [change_before _ _ _ _ hx,change_before _ _ _ _ (Rat.le_trans le hx)]
        exact prev
      · exact prev

/-- Load beat/BPM pairs in beat order. Later entries at the same beat win.
Report all nonpositive BPMs in input order. -/
def schedule (changes : Timeline Rat Rat) :
    Except (Timeline Rat Rat) TempoMap :=
  let invalid := changes.filter fun e => e.event ≤ 0
  if invalid.isEmpty then
    let sorted := changes.mergeSort earlier
    .ok (sorted.foldl applyRow m)
  else .error invalid

theorem schedule_ok (changes : Timeline Rat Rat) :
    (m.schedule changes).toOption.isSome ↔ ∀ e ∈ changes, 0 < e.event := by
  simp only [schedule]
  split
  · rename_i h
    simp [List.filter_eq_nil_iff] at h
    simp [Except.toOption]
    grind
  · rename_i h
    simp [List.filter_eq_nil_iff] at h
    simp [Except.toOption]
    grind

/-- Every invalid row is returned, including earlier entries at a repeated beat. -/
theorem schedule_error_iff (changes bad : Timeline Rat Rat) :
    m.schedule changes = .error bad ↔
      bad = changes.filter (fun e => e.event ≤ 0) ∧ bad ≠ [] := by
  simp only [schedule]
  generalize changes.filter (fun e => e.event ≤ 0) = invalid
  cases invalid <;> simp <;> grind

variable {changes : Timeline Rat Rat} {out : TempoMap}

private theorem scheduled (ok : m.schedule changes = .ok out) :
    out = (changes.mergeSort earlier).foldl applyRow m := by
  simp only [schedule] at ok
  split at ok <;> simp_all

theorem schedule_clock (ok : m.schedule changes = .ok out) :
    out.ticksPerMinute = m.ticksPerMinute := by
  rw [m.scheduled ok,fold_clock]

/-- The original clock applies through the first change, including its beat. -/
theorem schedule_before (ok : m.schedule changes = .ok out) (x : Rat)
    (early : ∀ e ∈ changes, x ≤ e.atTime) : out.timeAt x = m.timeAt x := by
  rw [m.scheduled ok]
  exact m.fold_before _ x (fun d mem => early d (List.mem_mergeSort.mp mem))

/-- Use the last input row at beat b until the next distinct change.
The formula includes both endpoints, before any tick rounding. -/
theorem schedule_segment (ok : m.schedule changes = .ok out) (b bpm x : Rat)
    (last : (changes.filter (·.atTime == b)).getLast? = some ⟨b,bpm⟩)
    (le : b ≤ x) (gap : ∀ d ∈ changes, b < d.atTime → x ≤ d.atTime) :
    out.timeAt x = out.timeAt b + (x-b) * (m.ticksPerMinute / bpm) := by
  have valid := (m.schedule_ok changes).mp (by rw [ok]; rfl)
  have pos : 0 < bpm := valid _ (List.mem_filter.mp (List.mem_of_getLast? last)).1
  rw [m.scheduled ok]
  apply m.fold_segment _ b bpm x pos le
  · rw [stable,last]
  · exact fun d mem => gap d (List.mem_mergeSort.mp mem)
  · exact orderedRows changes

private theorem clock_ext {a b : TempoMap} (rate : a.ticksPerMinute = b.ticksPerMinute)
    (same : ∀ x, a.timeAt x = b.timeAt x) : a = b := by
  have inverse : a.beatAtTime = b.beatAtTime := by
    funext t
    rw [← a.beatAtTime_timeAt (b.beatAtTime t),same,b.timeAt_beatAtTime]
  have direct := funext same
  cases a
  cases b
  congr

private theorem fold_agree (a b : TempoMap) (xs : List Row) (lo : Rat)
    (order : ∀ e ∈ xs, lo ≤ e.atTime) (rate : a.ticksPerMinute = b.ticksPerMinute)
    (same : ∀ x, lo ≤ x → a.timeAt x = b.timeAt x) :
    ∀ x, lo ≤ x → (xs.foldl applyRow a).timeAt x = (xs.foldl applyRow b).timeAt x := by
  induction xs generalizing a b with
  | nil => exact same
  | cons e es ih =>
    obtain ⟨lower,tail⟩ := List.forall_mem_cons.mp order
    rw [List.foldl_cons,List.foldl_cons]
    unfold applyRow
    split
    · rename_i pos
      apply ih (a.change e.atTime e.event pos) (b.change e.atTime e.event pos) tail rate
      intro x hx
      by_cases h : x ≤ e.atTime
      · rw [change_before _ _ _ _ h,change_before _ _ _ _ h,same x hx]
      · have le : e.atTime ≤ x := by grind
        rw [change_after _ _ _ _ le,change_after _ _ _ _ le,rate,same _ lower]
    · exact ih _ _ tail rate same

private theorem startAt_eq (e : Row) (pos : 0 < e.event) (x : Rat) (le : e.atTime ≤ x) :
    (m.startAt e.atTime e.event pos).timeAt x = (applyRow m e).timeAt x := by
  rw [applyRow,dite_eq_left pos,change_after _ _ _ _ le]
  simp only [startAt,Tempo.toMap,Tempo.timeAt,Tempo.ticksPerBeat]
  grind

private abbrev Compiled (base : TempoMap) (xs : List Row) :=
  {out : TempoMap // out = xs.foldl applyRow base}

private def joinAt (e : Row) (pos : 0 < e.event) (ys : List Row)
    (order : ∀ d ∈ ys, e.atTime ≤ d.atTime)
    (right : Compiled (m.startAt e.atTime e.event pos) ys) : Compiled m (e::ys) :=
  have same : right.val.timeAt e.atTime = m.timeAt e.atTime := by
    rw [right.property,fold_before _ _ _ order,startAt_eq _ _ _ _ Rat.le_refl,
      applyRow,dite_eq_left pos,change_before _ _ _ _ Rat.le_refl]
  ⟨m.splice e.atTime right.val same,by
    apply clock_ext
    · exact (m.fold_clock _).symm
    intro x
    simp only [splice]
    split
    · rename_i h
      exact (m.fold_before _ x (List.forall_mem_cons.mpr
        ⟨h,fun d mem => Rat.le_trans h (order d mem)⟩)).symm
    · rename_i h
      rw [right.property,List.foldl_cons]
      exact fold_agree _ _ _ _ order (by rw [applyRow,dite_eq_left pos]; rfl)
        (m.startAt_eq e pos) x (by grind)⟩

-- A fresh constant clock on the right prevents a lookup from descending
-- through earlier segments, including long runs of equal timestamps.
private def compile : (fuel : Nat) → (base : TempoMap) → (xs : List Row) →
    xs.Pairwise (fun a b => a.atTime ≤ b.atTime) → Compiled base xs
  | 0, base, xs, _ => ⟨xs.foldl applyRow base,rfl⟩
  | _+1, base, [], _ => ⟨base,rfl⟩
  | k+1, base, xs, order =>
    let mid := xs.length / 2
    let left := compile k base (xs.take mid) order.take
    match h : xs.drop mid with
    | [] => ⟨left.val,by
        have eq := List.take_append_drop mid xs
        rw [h,List.append_nil] at eq
        rw [left.property,eq]⟩
    | e::ys =>
      if pos : 0 < e.event then
        have sorted := List.pairwise_cons.mp (h ▸ order.drop (i := mid) :
          (e::ys).Pairwise (fun a b => a.atTime ≤ b.atTime))
        let right := compile k (left.val.startAt e.atTime e.event pos) ys sorted.2
        let tree := left.val.joinAt e pos ys sorted.1 right
        ⟨tree.val,by
          rw [tree.property,left.property,← List.foldl_append,← h,List.take_append_drop]⟩
      else ⟨xs.foldl applyRow base,rfl⟩

private def balanced (changes : Timeline Rat Rat) : Except (Timeline Rat Rat) TempoMap :=
  let invalid := changes.filter fun e => e.event ≤ 0
  if invalid.isEmpty then
    let sorted := changes.mergeSort earlier
    .ok (compile sorted.length m sorted (orderedRows changes)).val
  else .error invalid

@[csimp] private theorem schedule_fast : @schedule = @balanced := by
  funext base changes
  simp only [schedule,balanced]
  split
  · exact congrArg Except.ok (compile _ _ _ _).property.symm
  · rfl

end TempoMap

namespace Tempo
variable (m : Tempo)

/-- Earliest nonnegative tick at or after the beat. -/
def due (beat : Rat) := m.toMap.due beat

theorem due_le_iff (beat : Rat) (t : Nat) : m.due beat ≤ t ↔ beat ≤ m.beatAt t :=
  m.toMap.due_le_iff beat t

/-- All input ticks inside a closed beat span, if any. -/
def window? (span : Interval Rat) := m.toMap.window? span

theorem window_iff (span : Interval Rat) (t : Nat) :
    (∃ w, m.window? span = some w ∧ w.contains t) ↔ span.contains (m.beatAt t) :=
  m.toMap.window_iff span t

theorem window_none_iff (span : Interval Rat) :
    m.window? span = none ↔ ∀ t, ¬ span.contains (m.beatAt t) :=
  m.toMap.window_none_iff span

end Tempo

/-- A sequence of musical positions starting at index zero. Both the offset
and the spacing are in beats, independent of changes in tempo. -/
structure BeatGrid where
  first : Rat := 0
  step : Rat
  positive : 0 < step := by first | decide | grind
  deriving Repr

namespace BeatGrid
variable (g : BeatGrid) (m : TempoMap)

def beat (i : Nat) : Rat := g.first + i * g.step

/-- First index whose rounded playback tick is at least the requested tick.
At zero, include all positions that the clock clamps to zero. -/
def firstIndex : Nat → Nat
  | 0 => 0
  | t + 1 => (((m.beatAt t - g.first) / g.step).floor + 1).toNat

theorem firstIndex_le_iff (t i : Nat) :
    g.firstIndex m t ≤ i ↔ t ≤ m.due (g.beat i) := by
  cases t with
  | zero => simp [firstIndex]
  | succ t =>
    rw [firstIndex,Int.toNat_le,Int.add_one_le_iff,Rat.floor_lt_iff,
      Rat.intCast_natCast,Rat.div_lt_iff g.positive,Nat.succ_le_iff,
      ← Nat.not_le,m.due_le_iff,beat]
    grind

/-- Earliest grid playback tick at or after the request. -/
def nextTick (t : Nat) := m.due (g.beat (g.firstIndex m t))

theorem nextTick_spec (t : Nat) :
    t ≤ g.nextTick m t ∧
    ∀ i, t ≤ m.due (g.beat i) → g.nextTick m t ≤ m.due (g.beat i) := by
  refine ⟨(g.firstIndex_le_iff m t _).mp (Nat.le_refl _),fun i h => ?_⟩
  have le := Rat.natCast_le_natCast.mpr ((g.firstIndex_le_iff m t i).mpr h)
  have bound := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt g.positive)
  have due := (m.due_le_iff (g.beat i) _).mp (Nat.le_refl _)
  rw [nextTick,m.due_le_iff]
  unfold beat at *
  grind

/-- Number of positions due in [start, stop), counting coincident ticks. -/
def count (start stop : Nat) := g.firstIndex m stop - g.firstIndex m start

def indices (start stop : Nat) := List.range' (g.firstIndex m start) (g.count m start stop)

@[simp] theorem length_indices (start stop : Nat) :
    (g.indices m start stop).length = g.count m start stop := by
  simp [indices]

theorem mem_indices (start stop i : Nat) :
    i ∈ g.indices m start stop ↔
      start ≤ m.due (g.beat i) ∧ m.due (g.beat i) < stop := by
  rw [indices,count,List.mem_range',← g.firstIndex_le_iff,← Nat.not_le,← g.firstIndex_le_iff]
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · intro h
    exact ⟨i - g.firstIndex m start,by omega,by omega⟩

/-- Emit one event per index, in index order, even when several beats
round to the same playback tick. -/
def events (start stop : Nat) : Timeline Nat Nat :=
  (g.indices m start stop).map fun i => ⟨m.due (g.beat i),i⟩

theorem mem_events (start stop tick i : Nat) :
    Timed.mk tick i ∈ g.events m start stop ↔
      start ≤ tick ∧ tick < stop ∧ tick = m.due (g.beat i) := by
  simp only [events,List.mem_map,mem_indices,Timed.mk.injEq]
  grind

theorem firstIndex_mono {a b : Nat} (h : a ≤ b) : g.firstIndex m a ≤ g.firstIndex m b :=
  (g.firstIndex_le_iff m a _).mpr (Nat.le_trans h (g.nextTick_spec m b).1)

/-- Splitting an audio buffer preserves event order and multiplicity. -/
theorem events_append {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    g.events m a b ++ g.events m b c = g.events m a c := by
  have x := g.firstIndex_mono m ab
  have y := g.firstIndex_mono m bc
  have len : g.count m a c = g.count m a b + g.count m b c := by unfold count; omega
  have cut : g.firstIndex m a + g.count m a b = g.firstIndex m b := by unfold count; omega
  rw [events,events,events,← List.map_append,indices,indices,indices,len,
    ← List.range'_append_1,cut]

def due (i : Nat) := m.due (g.beat i)

def Occurs (t : Nat) := ∃ i, g.due m i = t

theorem due_mono {i j : Nat} (h : i ≤ j) : g.due m i ≤ g.due m j :=
  (g.firstIndex_le_iff m _ _).mp
    (Nat.le_trans ((g.firstIndex_le_iff m _ _).mpr (Nat.le_refl _)) h)

end BeatGrid

end Gamelib
