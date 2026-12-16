import Gamelib.Time.SnapshotLog
import Gamelib.Presentation.Markers
import Gamelib.Presentation.LoopMix
import Gamelib.Time.Clock

namespace Gamelib

/-- A schedule and the local cursors already running at its start. New voices
start at local tick zero, including those initially at zero gain. -/
structure LoopPlayback (C K : Type) where
  private mk ::
  private schedule : LoopMix C K ⊕ LoopBlend C K
  private adjustment : Option Nat
  private offsets : List ((C × K) × Cursor)

/-- Supply the cursor at the start of the overlap for every outgoing or steady
voice. Incoming voices always start from zero. -/
def LoopMix.playback {C K : Type} (mix : LoopMix C K)
    (existing : C → K → Cursor := fun _ _ => {}) : LoopPlayback C K :=
  ⟨.inl mix,none,mix.voices.filterMap fun (c,k,r) =>
    if r == .incoming then none else some ((c,k),existing c k)⟩

namespace LoopPlayback
variable {C K : Type} (play : LoopPlayback C K)

def window : Window := play.schedule.elim LoopMix.window LoopBlend.window

/-- Earliest cursor query or command accepted by this snapshot. -/
def since := max play.window.start (play.adjustment.getD 0)

variable [DecidableEq C] [DecidableEq K]

/-- Gain schedule for this segment. Use the previous segment for earlier ticks. -/
def levels (tick : Nat) : List (C × K × Rat) :=
  if play.adjustment.any (tick < ·) then [] else
  play.schedule.elim (fun mix => mix.sample tick) (fun blend => blend.sample tick)

private def atTick (tick : Nat) (key : C × K) : Cursor :=
  let base := ((play.offsets.find? fun row => row.1 == key).map Prod.snd).getD {}
  base.advance (tick - play.since)

def keys (tick : Nat) := (play.levels tick).map (fun row => (row.1,row.2.1))

/-- Return no cursor before this segment or after the voice has left the mix. -/
def cursor? (tick : Nat) (key : C × K) : Option Cursor :=
  if play.since ≤ tick ∧ key ∈ play.keys tick then some (play.atTick tick key) else none

/-- Read channel, key, gain and cursor in playback order. -/
def sample (tick : Nat) : List (C × K × Rat × Cursor) :=
  if tick < play.since then [] else
    (play.levels tick).map fun (c,k,g) => (c,k,g,play.atTick tick (c,k))

/-- Snapshot only allocated voices. A previously released voice gets a new
cursor if the next scene requests it again. -/
def retarget (target : LoopScene C K) (w : Window) : Option (LoopPlayback C K) :=
  if w.start < play.since then none else
    let next := play.schedule.elim (fun mix => mix.retarget target w)
      (fun blend => blend.retarget target w)
    some ⟨.inr next,none,(play.keys w.start).map fun key => (key,play.atTick w.start key)⟩

theorem sample_levels (tick : Nat) (started : play.window.start ≤ tick) :
    (play.sample tick).map (fun row => (row.1,row.2.1,row.2.2.1)) = play.levels tick := by
  by_cases h : tick < play.since
  · have stale : play.adjustment.any (tick < ·) = true := by
      unfold since at h
      cases he : play.adjustment <;> simp [he] at h ⊢ <;> omega
    simp [sample,h,levels,stale]
  simp [sample,h,List.map_map,Function.comp_def]

theorem cursor_advance {t u : Nat} {key : C × K} {x y : Cursor} (order : t ≤ u)
    (first : play.cursor? t key = some x) (last : play.cursor? u key = some y) :
    y = x.advance (u - t) := by
  unfold cursor? at first last
  split at first <;> try contradiction
  split at last <;> try contradiction
  cases first
  cases last
  unfold atTick
  simp only [Cursor.advance_add]
  congr 1
  omega

variable {target : LoopScene C K} {w : Window} {next : LoopPlayback C K}

theorem retarget_window (ok : play.retarget target w = some next) :
    play.window.start ≤ w.start ∧ next.window = w := by
  unfold retarget at ok
  split at ok
  · contradiction
  cases ok
  refine ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_not_gt ‹¬ w.start < play.since›),?_⟩
  cases play.schedule <;> rfl

private theorem saved (tick : Nat) (started : play.since ≤ tick) (key : C × K)
    (f : C × K → Cursor → Cursor) :
    (((play.keys tick).map fun k => (k,f k (play.atTick tick k))).find?
      (fun row => row.1 == key)).map Prod.snd = (play.cursor? tick key).map (f key) := by
  rw [List.find?_map]
  simp only [Function.comp_def,Option.map_map]
  cases h : (play.keys tick).find? (fun k => k == key) with
  | none =>
    have absent : key ∉ play.keys tick := fun mem =>
      List.find?_eq_none.mp h key mem (by simp)
    simp [cursor?,absent]
  | some k =>
    have same : k = key := by simpa using List.find?_some h
    subst k
    have mem := List.mem_of_find?_eq_some h
    simp [cursor?,mem,started]

/-- On the replacement schedule, every allocated voice advances from its old
cursor or from zero if absent at the switch. This also preserves pause state. -/
theorem retarget_cursor (ok : play.retarget target w = some next)
    (tick : Nat) (after : w.start ≤ tick) (key : C × K) (live : key ∈ next.keys tick) :
    next.cursor? tick key =
      some (((play.cursor? w.start key).getD {}).advance (tick - w.start)) := by
  have hw := (play.retarget_window ok).2
  unfold retarget at ok
  split at ok
  · contradiction
  cases ok
  have same := play.saved w.start (by omega) key (fun _ => id)
  simp only [id_eq,Option.map_id] at same
  rw [cursor?,atTick,since,hw]
  simp only [Option.getD_none,Nat.max_zero,after,live,and_self,ite_true,same]

omit [DecidableEq C] [DecidableEq K] in
private theorem current {tick : Nat} (h : play.since ≤ tick) :
    play.adjustment.any (tick < ·) = false := by
  unfold since at h
  cases he : play.adjustment <;> simp [he] at h ⊢ <;> omega

/-- Exclusive end of a voice's allocation, clipped to the requested horizon.
A voice missing from the snapshot has an empty interval. -/
def activeUntil (key : C × K) (stop : Nat) : Nat :=
  if key ∈ play.keys (max play.since play.window.stop) then stop
  else if key ∈ play.keys play.since then min stop play.window.stop else 0

theorem activeUntil_iff (key : C × K) (stop : Nat) {t : Nat} (h : play.since ≤ t) :
    t < play.activeUntil key stop ↔ t < stop ∧ key ∈ play.keys t := by
  have hs : play.window.start ≤ play.since := Nat.le_max_left _ _
  have ht := Nat.le_trans hs h
  have hm := Nat.le_trans hs (Nat.le_max_left play.since play.window.stop)
  unfold activeUntil keys levels
  rw [play.current h,play.current (Nat.le_refl _),play.current (Nat.le_max_left _ _)]
  simp only [Bool.false_eq_true,ite_false]
  unfold window at *
  cases e : play.schedule with
  | inl mix =>
    rw [e] at hs ht hm
    simp only [Sum.elim_inl] at hs ht hm ⊢
    classical
    simp only [mix.key_at key hm,mix.key_at key hs,mix.key_at key ht]
    split <;> (try split) <;> grind
  | inr plan =>
    simp only [Sum.elim_inr,LoopBlend.key_at]
    split <;> (try split) <;> grind

/-- A retarget preserves every sampled gain at the transition tick. -/
theorem retarget_level (ok : play.retarget target w = some next) (key : C × K) :
    LoopMix.level (next.levels w.start) key = LoopMix.level (play.levels w.start) key := by
  unfold retarget at ok
  split at ok
  · contradiction
  cases ok
  rw [levels,levels,play.current (by omega)]
  cases play.schedule with
  | inl mix => exact mix.retarget_start target w key
  | inr blend => exact (blend.retarget_start target w key).trans (blend.level_sample w.start key).symm

/-- Change selected local clocks at the given tick. The gain schedule continues.
Keep the old snapshot for queries before the command. -/
def setPaused (tick : Nat) (select : C → K → Bool) (paused : Bool) :
    Option (LoopPlayback C K) :=
  if tick < play.since then none else
    some ⟨play.schedule,some tick,(play.keys tick).map fun key =>
      let cursor := play.atTick tick key
      (key,if select key.1 key.2 then { cursor with paused } else cursor)⟩

section
variable {atTime : Nat} {select : C → K → Bool} {paused : Bool}
    (ok : play.setPaused atTime select paused = some next)
include ok

theorem setPaused_since : play.since ≤ atTime ∧ next.since = atTime := by
  unfold setPaused at ok
  split at ok
  · contradiction
  rename_i h
  cases ok
  unfold since window at *
  simp only [Option.getD_some]
  omega

theorem setPaused_levels {tick : Nat} (after : atTime ≤ tick) :
    next.levels tick = play.levels tick := by
  obtain ⟨before,eq⟩ := play.setPaused_since ok
  rw [levels,levels,next.current (eq ▸ after : next.since ≤ tick),
    play.current (Nat.le_trans before after)]
  unfold setPaused at ok
  split at ok
  · contradiction
  cases ok
  rfl

theorem setPaused_cursor (key : C × K) :
    next.cursor? atTime key = (play.cursor? atTime key).map fun c =>
      if select key.1 key.2 then { c with paused } else c := by
  obtain ⟨before,eq⟩ := play.setPaused_since ok
  have keysEq : next.keys atTime = play.keys atTime := by
    rw [keys,keys,play.setPaused_levels ok (Nat.le_refl _)]
  rw [cursor?,keysEq,eq]
  by_cases mem : key ∈ play.keys atTime
  · rw [ite_eq_left ⟨Nat.le_refl _,mem⟩,atTick,eq,Nat.sub_self]
    unfold setPaused at ok
    split at ok
    · contradiction
    cases ok
    have same := play.saved atTime before key (fun k c =>
      if select k.1 k.2 then { c with paused } else c)
    simp only [same]
    simp [cursor?,before,mem,Cursor.advance]
  simp [mem,cursor?]

end

/-- A row returned by the sampler uses exactly the cursor reported by lookup. -/
theorem sample_cursor {tick : Nat} {c : C} {k : K} {gain : Rat} {cursor : Cursor}
    (hit : (c,k,gain,cursor) ∈ play.sample tick) : play.cursor? tick (c,k) = some cursor := by
  unfold sample at hit
  split at hit
  · contradiction
  obtain ⟨⟨a,b,g⟩,mem,eq⟩ := List.mem_map.mp hit
  cases eq
  have live : (c,k) ∈ play.keys tick := List.mem_map.mpr ⟨_,mem,rfl⟩
  simp [cursor?,live,show play.since ≤ tick by omega]

variable {E : Type}

/-- Read a voice's markers in global ticks [a,b). A paused clock emits nothing.
Zero gain does not suppress events while a voice holds its slot. -/
def events (key : C × K) (region : Window) (markers : Timeline Nat E)
    (a b : Nat) : Timeline Nat E :=
  let base := play.atTick play.since key
  if base.paused then [] else
    let last := play.activeUntil key b
    (region.loopEvents markers (base.ticks + (a - play.since))
      (base.ticks + (last - play.since))).map fun m =>
        ⟨play.since + (m.atTime - base.ticks),m.event⟩

private theorem shifted_at (region : Window) (markers : Timeline Nat E)
    (s offset a b t : Nat) :
    ((region.loopEvents markers (offset + (a-s)) (offset + (b-s))).map
      (fun m => Timed.mk (s + (m.atTime - offset)) m.event)).filter (·.atTime == t) =
      if s ≤ t ∧ a ≤ t ∧ t < b then
        (markers.filter fun m => region.loopTick (offset + (t-s)) == m.atTime).map
          fun m => ⟨t,m.event⟩
      else [] := by
  rw [List.filter_map]
  by_cases h : s ≤ t
  · have eq := List.filter_congr (l := region.loopEvents markers (offset + (a-s)) (offset + (b-s)))
      (p := fun m => s + (m.atTime - offset) == t)
      (q := fun m => m.atTime == offset + (t-s)) (by
        intro m mem
        have := region.loopEvents_inside _ _ _ _ mem
        rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
        omega)
    simp only [Function.comp_def,eq,Window.loopEvents_at]
    split <;> split <;> first | rfl | omega | simp [Nat.add_sub_cancel_left,Nat.add_sub_of_le h]
  · rw [List.filter_eq_nil_iff.mpr (by
      intro m _
      simp only [Function.comp_apply,beq_iff_eq]
      omega)]
    simp [h]

private theorem atTick_eq (key : C × K) (t : Nat) :
    play.atTick t key = (play.atTick play.since key).advance (t-play.since) := by
  simp [atTick,Cursor.advance_add]

theorem events_at (key : C × K) (region : Window) (markers : Timeline Nat E)
    (a b t : Nat) :
    (play.events key region markers a b).filter (·.atTime == t) =
      if a ≤ t ∧ t < b then
        match play.cursor? t key with
        | none => []
        | some c => if c.paused then [] else
          (markers.filter fun m => region.loopTick c.ticks == m.atTime).map fun m => ⟨t,m.event⟩
      else [] := by
  simp only [events,cursor?]
  rw [play.atTick_eq key t]
  cases he : play.atTick play.since key with
  | mk offset paused =>
    cases paused
    · simp only [Bool.false_eq_true,ite_false,shifted_at,Cursor.advance]
      by_cases started : play.since ≤ t
      · simp only [started,true_and,play.activeUntil_iff key b started]
        split <;> split <;> (try split) <;> grind
      · simp [started]
    · simp [Cursor.advance]
      by_cases live : play.since ≤ t ∧ key ∈ play.keys t <;> simp [live]

theorem events_ordered (key : C × K) (region : Window) (markers : Timeline Nat E) (a b : Nat) :
    (play.events key region markers a b).Pairwise (fun x y => x.atTime ≤ y.atTime) := by
  simp only [events]
  split
  · exact .nil
  rw [List.pairwise_map]
  exact (region.loopEvents_ordered ..).imp fun {_ _} h =>
    Nat.add_le_add_left (Nat.sub_le_sub_right h _) _

theorem events_inside (key : C × K) (region : Window) (markers : Timeline Nat E)
    (a b : Nat) (x : Timed Nat E) (mem : x ∈ play.events key region markers a b) :
    a ≤ x.atTime ∧ x.atTime < b := by
  have hit : x ∈ (play.events key region markers a b).filter (·.atTime == x.atTime) := by
    simp [mem]
  rw [events_at] at hit
  split at hit
  · assumption
  · contradiction

theorem events_append (key : C × K) (region : Window) (markers : Timeline Nat E)
    (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    play.events key region markers a b ++ play.events key region markers b c =
      play.events key region markers a c := by
  refine Timed.ordered_ext _ _ (List.pairwise_append.mpr ⟨play.events_ordered ..,
    play.events_ordered ..,?_⟩) (play.events_ordered ..) ?_
  · intro x mx y my
    exact Nat.le_trans (Nat.le_of_lt (play.events_inside _ _ _ _ _ _ mx).2)
      (play.events_inside _ _ _ _ _ _ my).1
  · intro t
    rw [List.filter_append,events_at,events_at,events_at]
    by_cases h : t < b
    · simp [h,show ¬ b ≤ t by omega,show t < c by omega]
    · simp [h,show a ≤ t by omega,show b ≤ t by omega]

end LoopPlayback

/-- Retain the active playback snapshot at each command boundary. -/
structure LoopHistory (C K : Type) where
  private mk ::
  private log : SnapshotLog (LoopPlayback.since (C := C) (K := K))

def LoopPlayback.history {C K : Type} (play : LoopPlayback C K) : LoopHistory C K :=
  ⟨.start play⟩

namespace LoopHistory
variable {C K E : Type} (history : LoopHistory C K)

def latest := history.log.latest

def snapshot? (tick : Nat) := history.log.snapshot? tick

variable [DecidableEq C] [DecidableEq K]

private def update (command : LoopPlayback C K → Option (LoopPlayback C K)) :
    Option (LoopHistory C K) := do
  let next ← command history.latest
  return ⟨← history.log.push? next⟩

def retarget (target : LoopScene C K) (w : Window) :=
  history.update (·.retarget target w)

def setPaused (tick : Nat) (select : C → K → Bool) (paused : Bool) :=
  history.update (·.setPaused tick select paused)

def cursor? (tick : Nat) (key : C × K) :=
  (history.snapshot? tick).bind (·.cursor? tick key)

variable (key : C × K) (region : Window) (markers : Timeline Nat E)

private def reader (play : LoopPlayback C K) := play.events key region markers

private def batch (play : LoopPlayback C K) (t : Nat) : Timeline Nat E :=
  match play.cursor? t key with
  | none => []
  | some c => if c.paused then [] else
    (markers.filter fun m => region.loopTick c.ticks == m.atTime).map fun m => ⟨t,m.event⟩

/-- Read global ticks across all recorded interruptions, pauses and resumes. -/
def events := history.log.events (reader key region markers)

theorem events_at (a b t : Nat) :
    (history.events key region markers a b).filter (·.atTime == t) =
      if a ≤ t ∧ t < b then
        match history.cursor? t key with
        | none => []
        | some c => if c.paused then [] else
          (markers.filter fun m => region.loopTick c.ticks == m.atTime).map fun m => ⟨t,m.event⟩
      else [] := by
  rw [events,history.log.events_at (reader key region markers) (batch key region markers)
    (fun p => p.events_at key region markers)]
  unfold cursor? snapshot?
  cases history.log.snapshot? t <;> rfl

theorem events_ordered (a b : Nat) :
    (history.events key region markers a b).Pairwise (fun x y => x.atTime ≤ y.atTime) :=
  history.log.events_ordered (reader key region markers) (batch key region markers)
    (fun p => p.events_at key region markers) (fun p => p.events_ordered key region markers) a b

theorem events_inside (a b : Nat) (x : Timed Nat E)
    (mem : x ∈ history.events key region markers a b) : a ≤ x.atTime ∧ x.atTime < b :=
  history.log.events_inside (reader key region markers) (batch key region markers)
    (fun p => p.events_at key region markers) a b x mem

theorem events_append (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    history.events key region markers a b ++ history.events key region markers b c =
      history.events key region markers a c :=
  history.log.events_append (reader key region markers) (batch key region markers)
    (fun p => p.events_at key region markers) (fun p => p.events_ordered key region markers)
    a b c ab bc

/-- Seek through recorded commands and extend the index as new commands arrive. -/
structure Index (C K : Type) where
  private mk ::
  private rows : SnapshotLog.Index (LoopPlayback.since (C := C) (K := K))

def index : Index C K := ⟨history.log.index⟩

def Index.toHistory (idx : Index C K) : LoopHistory C K := ⟨idx.rows.toLog⟩

private def Index.update (idx : Index C K)
    (command : LoopPlayback C K → Option (LoopPlayback C K)) : Option (Index C K) := do
  let next ← command idx.toHistory.latest
  return ⟨← idx.rows.push? next⟩

def Index.retarget (idx : Index C K) (target : LoopScene C K) (w : Window) :=
  idx.update (·.retarget target w)

def Index.setPaused (idx : Index C K) (tick : Nat) (select : C → K → Bool) (paused : Bool) :=
  idx.update (·.setPaused tick select paused)

omit [DecidableEq C] [DecidableEq K] in
private theorem index_update (command : LoopPlayback C K → Option (LoopPlayback C K)) :
    history.index.update command = (history.update command).map index := by
  unfold Index.update update
  change (do
    let next ← command history.latest
    return Index.mk (← history.log.index.push? next)) = _
  cases command history.latest with
  | none => rfl
  | some next =>
    simp only [Option.bind_eq_bind,Option.bind_some,SnapshotLog.index_push]
    cases history.log.push? next <;> rfl

theorem index_retarget (target : LoopScene C K) (w : Window) :
    history.index.retarget target w = (history.retarget target w).map index :=
  history.index_update _

theorem index_setPaused (tick : Nat) (select : C → K → Bool) (paused : Bool) :
    history.index.setPaused tick select paused = (history.setPaused tick select paused).map index :=
  history.index_update _

def Index.snapshot? (idx : Index C K) (tick : Nat) := idx.rows.snapshot? tick

def Index.cursor? (idx : Index C K) (tick : Nat) (voice : C × K) :=
  (idx.snapshot? tick).bind (·.cursor? tick voice)

def Index.events (idx : Index C K) (voice : C × K) (w : Window) (cues : Timeline Nat E) :=
  idx.rows.events (reader voice w cues)

omit [DecidableEq C] [DecidableEq K] in
theorem index_snapshot (tick : Nat) :
    history.index.snapshot? tick = history.snapshot? tick :=
  history.log.index_snapshot tick

theorem index_cursor (tick : Nat) :
    history.index.cursor? tick key = history.cursor? tick key := by
  rw [Index.cursor?,index_snapshot,cursor?]

theorem index_events (a b : Nat) :
    history.index.events key region markers a b = history.events key region markers a b :=
  history.log.index_events (reader key region markers) a b

section
omit [DecidableEq C] [DecidableEq K]

/-- Retain the last schedule at or before the cut, including its unfinished fades. -/
def fork? (cut : Nat) : Option (LoopHistory C K) :=
  (history.log.fork? cut).map LoopHistory.mk

def Index.fork? (idx : Index C K) (cut : Nat) : Option (LoopHistory C K) :=
  (idx.rows.fork? cut).map LoopHistory.mk

theorem index_fork (cut : Nat) : history.index.fork? cut = history.fork? cut := by
  simp only [Index.fork?,index,SnapshotLog.index_fork,fork?]

private theorem fork_log {branch : LoopHistory C K} {cut : Nat}
    (ok : history.fork? cut = some branch) : history.log.fork? cut = some branch.log := by
  obtain ⟨l,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact h

theorem fork_snapshot {branch : LoopHistory C K} {cut : Nat}
    (ok : history.fork? cut = some branch) (tick : Nat) :
    branch.snapshot? tick = history.snapshot? (min cut tick) :=
  history.log.fork_snapshot (history.fork_log ok) tick

end

theorem fork_cursor {branch : LoopHistory C K} {cut : Nat}
    (ok : history.fork? cut = some branch) (tick : Nat) (past : tick ≤ cut) :
    branch.cursor? tick key = history.cursor? tick key := by
  rw [cursor?,history.fork_snapshot ok,Nat.min_eq_right past,cursor?]

theorem fork_events {branch : LoopHistory C K} {cut : Nat}
    (ok : history.fork? cut = some branch) (a b : Nat) (past : b ≤ cut+1) :
    branch.events key region markers a b = history.events key region markers a b :=
  history.log.fork_events (reader key region markers) (history.fork_log ok) a b past

end LoopHistory
end Gamelib
