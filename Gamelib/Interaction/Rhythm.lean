import Gamelib.Interaction.Consumption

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

/-- Replace the tempo after beat b, preserving its exact time and all earlier beats. -/
def change (b bpm : Rat) (positive : 0 < bpm := by first | decide | grind) : TempoMap :=
  let period := (m.ticksPerMinute : Rat) / bpm
  let next : Tempo := ⟨bpm,m.ticksPerMinute,m.timeAt b - b * period,positive,m.resolution⟩
  m.splice b next.toMap (by
    change m.timeAt b - b * period + b * period = m.timeAt b
    grind)

theorem change_before (b bpm : Rat) (positive : 0 < bpm) {x : Rat} (h : x ≤ b) :
    (m.change b bpm positive).timeAt x = m.timeAt x := by
  simp only [change, splice, ite_eq_left h]

theorem change_after (b bpm : Rat) (positive : 0 < bpm) {x : Rat} (h : b ≤ x) :
    (m.change b bpm positive).timeAt x = m.timeAt b + (x-b) * (m.ticksPerMinute / bpm) := by
  simp only [change, splice, Tempo.toMap, Tempo.timeAt, Tempo.ticksPerBeat]
  split <;> grind

/-- Earliest nonnegative tick at or after the requested beat. -/
def due (beat : Rat) := (m.timeAt beat).ceil.toNat

theorem due_le_iff (beat : Rat) (t : Nat) : m.due beat ≤ t ↔ beat ≤ m.beatAt t := by
  rw [due, Int.toNat_le, Rat.ceil_le_iff, Rat.intCast_natCast, m.before, beatAt]

private theorem upper (beat : Rat) (t : Nat) :
    (t : Int) ≤ (m.timeAt beat).floor ↔ m.beatAt t ≤ beat := by
  rw [Rat.le_floor_iff, Rat.intCast_natCast, m.afterTime, beatAt]

/-- Round both endpoints inward. A closed beat span can contain no input tick. -/
def window? (span : Interval Rat) : Option (Interval Nat) :=
  let lo := m.due span.first
  let hi := (m.timeAt span.last).floor
  if h : (lo : Int) ≤ hi then some ⟨lo,hi.toNat,by omega⟩ else none

theorem window_iff (span : Interval Rat) (t : Nat) :
    (∃ w, m.window? span = some w ∧ w.contains t) ↔ span.contains (m.beatAt t) := by
  simp only [Interval.contains, ← m.due_le_iff, ← m.upper, window?]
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

private theorem limits {span : Interval Rat} {w : Interval Nat} (h : m.window? span = some w) :
    span.first ≤ m.beatAt w.first ∧ m.beatAt w.last ≤ span.last := by
  exact ⟨((m.window_iff span _).mp ⟨w,h,Nat.le_refl _,w.ordered⟩).1,
    ((m.window_iff span _).mp ⟨w,h,w.ordered,Nat.le_refl _⟩).2⟩

variable {K : Type} (key : K) (observe hit : Interval Rat)

/-- Convert the observation and hit spans to an input prompt. Reject a hit span
outside the observation span and any hit span without a sample. -/
def prompt? : Option (Prompt K) :=
  if h : observe.first ≤ hit.first ∧ hit.last ≤ observe.last then
    match hw : m.window? hit with
    | none => none
    | some target =>
      some { key, target, start := m.due observe.first, stop := (m.timeAt observe.last).floor.toNat
             begins := (m.due_le_iff ..).mpr (Rat.le_trans h.1 (m.limits hw).1)
             ends := by
               have := (m.upper ..).mpr (Rat.le_trans (m.limits hw).2 h.2)
               omega }
  else none

theorem prompt_iff :
    (m.prompt? key observe hit).isSome ↔
      observe.first ≤ hit.first ∧ hit.last ≤ observe.last ∧ ∃ t, hit.contains (m.beatAt t) := by
  unfold prompt?
  split
  · rename_i h
    split
    · rename_i no
      simp [h.1,h.2,m.window_none_iff _ |>.mp no]
    · rename_i target hw
      have yes := (m.window_iff hit _).mp ⟨_,hw,Nat.le_refl _,target.ordered⟩
      simp [h.1,h.2,show ∃ t, hit.contains (m.beatAt t) from ⟨_,yes⟩]
  · grind

theorem prompt_spec {p : Prompt K} (ok : m.prompt? key observe hit = some p) (t : Nat) :
    p.key = key ∧ (p.start ≤ t ∧ t ≤ p.stop ↔ observe.contains (m.beatAt t)) ∧
      (p.target.contains t ↔ hit.contains (m.beatAt t)) := by
  unfold prompt? at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i h target hw
  cases ok
  refine ⟨rfl,?_,?_⟩
  · have upper := (m.upper ..).mpr (Rat.le_trans (m.limits hw).2 h.2)
    simp only [Interval.contains, ← m.due_le_iff, ← m.upper]
    omega
  · change target.contains t ↔ hit.contains (m.beatAt t)
    rw [← m.window_iff, hw]
    constructor
    · exact fun mem => ⟨_,rfl,mem⟩
    · rintro ⟨_,eq,mem⟩
      cases eq
      exact mem

/-- Load beat/BPM pairs in beat order. Later entries at the same beat win.
Report all nonpositive BPMs in input order. -/
def schedule (changes : Timeline Rat Rat) :
    Except (Timeline Rat Rat) TempoMap :=
  let invalid := changes.filter fun e => e.event ≤ 0
  if invalid.isEmpty then
    let sorted := changes.mergeSort fun a b => a.atTime ≤ b.atTime
    .ok (sorted.foldl (fun acc e =>
      if h : 0 < e.event then acc.change e.atTime e.event h else acc) m)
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

variable {K : Type} (key : K) (observe hit : Interval Rat)

/-- Require a sampled hit window within the observation span. -/
def prompt? := m.toMap.prompt? key observe hit

theorem prompt_iff :
    (m.prompt? key observe hit).isSome ↔
      observe.first ≤ hit.first ∧ hit.last ≤ observe.last ∧ ∃ t, hit.contains (m.beatAt t) :=
  m.toMap.prompt_iff key observe hit

theorem prompt_spec {p : Prompt K} (ok : m.prompt? key observe hit = some p) (t : Nat) :
    p.key = key ∧ (p.start ≤ t ∧ t ≤ p.stop ↔ observe.contains (m.beatAt t)) ∧
      (p.target.contains t ↔ hit.contains (m.beatAt t)) :=
  m.toMap.prompt_spec key observe hit ok t

end Tempo

/-- Press and rest spans use the same beat coordinates. -/
inductive BeatCue (K : Type) where
  | press (key : K) (observe hit : Interval Rat)
  | rest (key : K) (span : Interval Rat)

namespace BeatCue
variable {K : Type} (m : TempoMap)

def prepare? : BeatCue K → Option (InputCue K)
  | .press key observe hit => (m.prompt? key observe hit).map InputCue.press
  | .rest key span => (m.window? span).map (InputCue.rest key)

/-- Keep chart order. A failed chart reports all invalid zero-based row indices. -/
def compile (cs : List (BeatCue K)) : Except (List Nat) (List (InputCue K)) :=
  let rows := cs.map (prepare? m)
  if rows.all Option.isSome then .ok (rows.filterMap id)
  else .error (rows.zipIdx.filterMap fun (cue,i) => if cue.isNone then some i else none)

theorem compile_ok (cs : List (BeatCue K)) :
    (compile m cs).toOption.isSome ↔ ∀ c ∈ cs, (prepare? m c).isSome := by
  simp only [compile]
  split <;> simp_all [Except.toOption,List.all_eq_true]

theorem compile_length {cs : List (BeatCue K)} {out : List (InputCue K)}
    (ok : compile m cs = .ok out) : out.length = cs.length := by
  simp only [compile] at ok
  split at ok <;> try contradiction
  rename_i all
  cases ok
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.all_cons,Bool.and_eq_true] at all
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp all.1
    simp only [List.map_cons,hx,List.filterMap_cons,id_eq,List.length_cons,ih all.2]

end BeatCue
end Gamelib
