import Gamelib.Presentation.LoopMix
import Gamelib.Time.Clock

/-! Sample gains and cursors, retarget fades and pause individual voices. -/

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

/-- Starting cursor for a voice, defaulting to zero when no offset was saved.
Use `cursor?` to check whether the voice holds a slot at a given tick. -/
def baseCursor (key : C × K) : Cursor := play.atTick play.since key

theorem cursor?_eq (tick : Nat) (key : C × K) :
    play.cursor? tick key = if play.since ≤ tick ∧ key ∈ play.keys tick then
      some ((play.baseCursor key).advance (tick - play.since)) else none := by
  simp [cursor?,baseCursor,atTick,Cursor.advance_add]

end LoopPlayback
end Gamelib
