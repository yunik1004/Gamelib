import Gamelib.Time.Voices

namespace Gamelib

/-- Linear rise and fall times in ticks. Zero means an immediate transition. -/
structure Fade where
  rise : Nat := 0
  fall : Nat := 0
  deriving Repr, DecidableEq

namespace Fade

/-- Fraction of a linear ramp completed after a given number of ticks. -/
def progress (duration elapsed : Nat) : Rat :=
  if duration ≤ elapsed then 1 else (elapsed : Rat) / duration

theorem progress_bounds (duration elapsed : Nat) :
    0 ≤ progress duration elapsed ∧ progress duration elapsed ≤ 1 := by
  unfold progress
  split
  · decide
  · have pos := Rat.natCast_pos.mpr (show 0 < duration by omega)
    constructor
    · rw [← Rat.not_lt,Rat.div_lt_iff pos,Rat.zero_mul,Rat.not_lt]
      exact Rat.natCast_nonneg
    · apply Rat.le_of_lt
      rw [Rat.div_lt_iff pos,Rat.one_mul,Rat.natCast_lt_natCast]
      omega

/-- Sample a scheduled window. Cap each ramp at the window length.
Where ramps overlap, take the smaller gain. -/
def gain (f : Fade) (w : Window) (tick : Nat) : Rat :=
  if w.active tick then
    let duration := w.stop - w.start
    let out := min f.fall duration
    min (progress (min f.rise duration) (tick - w.start))
      (if out = 0 then 1 else 1 - progress out (tick - (w.stop - out)))
  else 0

theorem gain_rising (f : Fade) (w : Window) (tick : Nat) (on : w.active tick)
    (down : tick + f.fall ≤ w.stop) :
    f.gain w tick = progress (min f.rise (w.stop-w.start)) (tick-w.start) := by
  rw [gain,ite_eq_left on]
  have off : tick - (w.stop - min f.fall (w.stop-w.start)) = 0 := by omega
  have upper := (progress_bounds (min f.rise (w.stop-w.start)) (tick-w.start)).2
  simp only [off]
  split
  · simp [Rat.min_def,upper]
  · rename_i h
    have nz : ¬ min f.fall (w.stop-w.start) ≤ 0 := by omega
    have zero : progress (min f.fall (w.stop-w.start)) 0 = 0 := by
      simp [progress,nz,Rat.div_def,Rat.zero_mul]
    rw [zero]
    rw [show (1 : Rat) - 0 = 1 by decide +kernel,Rat.min_def,ite_eq_left upper]

theorem gain_full (f : Fade) (w : Window) (tick : Nat) (on : w.active tick)
    (up : w.start + f.rise ≤ tick) (down : tick + f.fall ≤ w.stop) :
    f.gain w tick = 1 := by
  rw [gain_rising _ _ _ on down,progress,ite_eq_left (by omega)]

theorem gain_bounds (f : Fade) (w : Window) (tick : Nat) :
    0 ≤ f.gain w tick ∧ f.gain w tick ≤ 1 := by
  unfold gain
  split
  · dsimp only
    have a := progress_bounds (min f.rise (w.stop - w.start)) (tick - w.start)
    have b := progress_bounds (min f.fall (w.stop - w.start))
      (tick - (w.stop - min f.fall (w.stop - w.start)))
    rw [Rat.min_def]
    grind
  · decide

theorem gain_inactive (f : Fade) {w : Window} {tick : Nat} (h : ¬ w.active tick) :
    f.gain w tick = 0 := by simp [gain,h]

theorem gain_immediate (w : Window) (tick : Nat) :
    ({} : Fade).gain w tick = if w.active tick then 1 else 0 := by
  simp [gain,progress,Rat.min_def]

/-- Match a falling ramp to a rising ramp over the shared interval.
Reject gaps and reversed endpoints. Adjacent windows switch immediately. -/
def crossfade (a b : Window) : Option (Fade × Fade) :=
  if a.start ≤ b.start ∧ b.start ≤ a.stop ∧ a.stop ≤ b.stop then
    let overlap := a.stop - b.start
    some (⟨0,overlap⟩,⟨overlap,0⟩)
  else none

theorem crossfade_gains (a b : Window) (start : a.start ≤ b.start) (stop : a.stop ≤ b.stop)
    (tick : Nat) (left : b.start ≤ tick) (right : tick < a.stop) :
    let overlap := a.stop - b.start
    let t := ((tick - b.start : Nat) : Rat) / overlap
    (Fade.mk 0 overlap).gain a tick = 1 - t ∧ (Fade.mk overlap 0).gain b tick = t := by
  let d := a.stop - b.start
  have aOn : a.active tick := by simp [Window.active]; omega
  have bOn : b.active tick := by simp [Window.active]; omega
  have pos : d ≠ 0 := by unfold d; omega
  have da : min d (a.stop - a.start) = d := by unfold d; omega
  have db : min d (b.stop - b.start) = d := by unfold d; omega
  have first : a.stop - d = b.start := by unfold d; omega
  have bounds := progress_bounds d (tick - b.start)
  have linear : progress d (tick - b.start) = ((tick - b.start : Nat) : Rat) / d := by
    unfold progress
    rw [ite_eq_right (by unfold d; omega)]
  change (Fade.mk 0 d).gain a tick = 1 - ((tick - b.start : Nat) : Rat) / d ∧
    (Fade.mk d 0).gain b tick = ((tick - b.start : Nat) : Rat) / d
  have zero (n) : progress 0 n = 1 := by simp [progress]
  simp [gain,aOn,bOn,da,db,pos,first,zero,Rat.min_def]
  grind

theorem crossfade_sum {a b : Window} {outgoing incoming : Fade}
    (hit : crossfade a b = some (outgoing,incoming)) (tick : Nat)
    (left : b.start ≤ tick) (right : tick < a.stop) :
    outgoing.gain a tick + incoming.gain b tick = 1 := by
  unfold crossfade at hit
  split at hit
  · rename_i ok
    cases hit
    obtain ⟨x,y⟩ := crossfade_gains a b ok.1 ok.2.2 tick left right
    rw [x,y,Rat.sub_add_cancel]
  · contradiction

private theorem rise_iff (level : Rat) (hi : level ≤ 1) (d n : Nat) :
    level ≤ progress d n ↔ (level * d).ceil.toNat ≤ n := by
  rw [Int.toNat_le,Rat.ceil_le_iff,Rat.intCast_natCast,progress]
  split
  · rename_i le
    have bound := Rat.mul_le_mul_of_nonneg_right hi (Rat.natCast_nonneg (a := d))
    rw [Rat.one_mul] at bound
    exact iff_of_true hi (Rat.le_trans bound (Rat.natCast_le_natCast.mpr le))
  · have pos := Rat.natCast_pos.mpr (show 0 < d by omega)
    rw [← Rat.not_lt,Rat.div_lt_iff pos,Rat.not_lt]

private theorem fall_iff (level : Rat) (hi : level ≤ 1) (d n : Nat) (lt : n < d) :
    level ≤ 1 - progress d n ↔ n ≤ ((1-level) * d).floor.toNat := by
  have pos := Rat.natCast_pos.mpr (show 0 < d by omega)
  have nonneg : 0 ≤ ((1-level) * d).floor := by
    rw [Rat.le_floor_iff]
    have bound := Rat.mul_le_mul_of_nonneg_right (show 0 ≤ 1-level by grind)
      (Rat.natCast_nonneg (a := d))
    simpa using bound
  rw [Int.le_toNat nonneg,Rat.le_floor_iff,Rat.intCast_natCast,progress,ite_eq_right (by omega)]
  have div : (n : Rat) / d ≤ 1-level ↔ (n : Rat) ≤ (1-level) * d := by
    rw [← Rat.not_lt,Rat.lt_div_iff pos,Rat.not_lt]
  rw [← div]
  grind

/-- Offset at which the rising ramp reaches the level. A short window
or a falling ramp can prevent the clip from ever reaching it. -/
def riseTicks (f : Fade) (w : Window) (level : Rat) :=
  (level * (min f.rise (w.stop - w.start) : Nat)).ceil.toNat

private def cutoff (f : Fade) (w : Window) (level : Rat) :=
  let len := w.stop - w.start
  let d := min f.fall len
  if level ≤ 1 then min len (len - d + ((1-level) * d).floor.toNat + 1) else 0

/-- Count consecutive ticks at or above the level in a played prefix. -/
def gainTicks (f : Fade) (w : Window) (level : Rat) (played : Nat) :=
  min played (f.cutoff w level) - f.riseTicks w level

theorem gainTicks_iff (f : Fade) (w : Window) (level : Rat) (played tick : Nat) :
    let first := w.start + f.riseTicks w level
    first ≤ tick ∧ tick < first + f.gainTicks w level played ↔
      w.active tick ∧ tick < w.start + played ∧ level ≤ f.gain w tick := by
  dsimp only [gainTicks,cutoff,riseTicks]
  by_cases hi : level ≤ 1
  case neg =>
    have bound := (gain_bounds f w tick).2
    rw [ite_eq_right hi]
    have bad : ¬ level ≤ f.gain w tick := fun le => hi (Rat.le_trans le bound)
    simp [bad]
  rw [ite_eq_left hi]
  by_cases on : w.active tick
  case neg =>
    simp [on]
    simp [Window.active] at on
    omega
  rw [gain,ite_eq_left on]
  dsimp only
  have active := on
  simp [Window.active] at active
  have enough (a b : Rat) : level ≤ min a b ↔ level ≤ a ∧ level ≤ b := by
    rw [Rat.min_def]
    grind
  rw [enough,rise_iff level hi]
  split
  · simp only [on,hi,true_and,and_true]
    omega
  · rw [fall_iff level hi _ _ (by omega)]
    simp only [on,true_and]
    omega

private def afterRise (level : Rat) (d : Nat) :=
  if d = 0 then 0 else (level*d).floor.toNat+1

private theorem afterRise_iff {level : Rat} (lo : 0 ≤ level) (hi : level < 1) (d n : Nat) :
    level < progress d n ↔ afterRise level d ≤ n := by
  by_cases zero : d = 0
  · simp [zero,progress,afterRise,hi]
  have pos := Rat.natCast_pos.mpr (show 0 < d by omega)
  have nonneg : 0 ≤ (level*d).floor := by
    rw [Rat.le_floor_iff]
    simpa using Rat.mul_nonneg lo (Rat.le_of_lt pos)
  rw [afterRise,ite_eq_right zero,Nat.succ_le_iff,Int.toNat_lt nonneg,Rat.floor_lt_iff,
    Rat.intCast_natCast,progress]
  split
  · rename_i le
    have bound := Rat.mul_lt_mul_of_pos_right hi pos
    rw [Rat.one_mul] at bound
    have := Rat.natCast_le_natCast.mpr le
    grind
  · exact Rat.lt_div_iff pos

private theorem beforeFall_iff {level : Rat} (d n : Nat) (lt : n < d) :
    level < 1 - progress d n ↔ n < ((1-level) * d).ceil.toNat := by
  have pos := Rat.natCast_pos.mpr (show 0 < d by omega)
  rw [Int.lt_toNat,Rat.lt_ceil_iff,Rat.intCast_natCast,progress,ite_eq_right (by omega),
    ← Rat.div_lt_iff pos]
  grind

/-- The part of the scheduled window strictly above a gain cap. -/
def above (f : Fade) (w : Window) (cap : Rat) : Option Window :=
  if cap < 0 then some w else if cap < 1 then
    let len := w.stop-w.start
    let d := min f.fall len
    let start := w.start + afterRise cap (min f.rise len)
    let stop := min w.stop (w.stop-d + ((1-cap)*d).ceil.toNat)
    if h : start < stop then some ⟨start,stop,h⟩ else none
  else none

theorem above_iff (f : Fade) (w : Window) (cap : Rat) (tick : Nat) :
    (∃ v, f.above w cap = some v ∧ v.active tick) ↔ w.active tick ∧ cap < f.gain w tick := by
  obtain ⟨lo,hi⟩ := f.gain_bounds w tick
  unfold above
  split
  · have : cap < f.gain w tick := by grind
    simp [this]
  rename_i nonneg
  split
  case isFalse =>
    have : ¬cap < f.gain w tick := by grind
    simp [this]
  rename_i small
  dsimp only
  have bounds : (∀ a b : Nat,
      (∃ v, (if h : a < b then some (Window.mk a b h) else none) = some v ∧ v.active tick) ↔
        a ≤ tick ∧ tick < b) := by
    intro a b
    split <;> simp [Window.active] <;> omega
  rw [bounds]
  by_cases on : w.active tick
  case neg =>
    simp [on]
    simp [Window.active] at on
    omega
  rw [gain,ite_eq_left on]
  dsimp only
  simp only [on,true_and]
  simp [Window.active] at on
  have both (a b : Rat) : cap < min a b ↔ cap < a ∧ cap < b := by
    rw [Rat.min_def]
    grind
  rw [both,afterRise_iff (Rat.not_lt.mp nonneg) small]
  split
  · simp only [small,and_true]
    omega
  · rw [beforeFall_iff _ _ (by omega)]
    have pos : 0 < ((1-cap)*min f.fall (w.stop-w.start)).ceil.toNat := by
      rw [Int.lt_toNat,Rat.lt_ceil_iff]
      simpa using Rat.mul_pos (show 0 < 1-cap by grind)
        (Rat.natCast_pos.mpr (show 0 < min f.fall (w.stop-w.start) by omega))
    omega

/-- Translate a gain requirement into a playback minimum. An impossible
request yields one tick beyond the full window for use with minimumFor. -/
def requiredTicks (f : Fade) (w : Window) (level : Rat) (need : Nat) :=
  let len := w.stop - w.start
  if need = 0 then 0
  else if need ≤ f.gainTicks w level len then f.riseTicks w level + need
  else len + 1

theorem requiredTicks_iff (f : Fade) (w : Window) (level : Rat) (need played : Nat)
    (bound : played ≤ w.stop - w.start) :
    f.requiredTicks w level need ≤ played ↔ need ≤ f.gainTicks w level played := by
  unfold requiredTicks gainTicks
  dsimp only
  split
  · omega
  · split <;> omega

@[simp] theorem riseTicks_zero (f : Fade) (w : Window) : f.riseTicks w 0 = 0 := by
  simp [riseTicks]
  decide

theorem gainTicks_zero (f : Fade) (w : Window) (played : Nat)
    (bound : played ≤ w.stop - w.start) : f.gainTicks w 0 played = played := by
  have le : f.gainTicks w 0 played ≤ played := by unfold gainTicks; omega
  have ordered := w.ordered
  have eq := f.gainTicks_iff w 0 played (w.start + f.gainTicks w 0 played)
  simp only [riseTicks_zero,Nat.add_zero,Window.active,Bool.and_eq_true,decide_eq_true_eq,
    (f.gain_bounds w _).1] at eq
  grind

/-- Minimum slot length preserving both ramp durations and giving at
least need ticks at or above level, for levels up to one. The ramps may overlap. -/
def fullSpan (f : Fade) (level : Rat) (need : Nat) :=
  let riseLoss := (level * f.rise).ceil.toNat
  let fallLoss := f.fall - (((1-level) * f.fall).floor.toNat + 1)
  max (max f.rise f.fall) (if need = 0 then 0 else riseLoss + need + fallLoss)

theorem fullSpan_iff (f : Fade) (w : Window) (level : Rat) (need : Nat) (hi : level ≤ 1) :
    let len := w.stop - w.start
    f.fullSpan level need ≤ len ↔
      f.rise ≤ len ∧ f.fall ≤ len ∧ need ≤ f.gainTicks w level len := by
  dsimp only [fullSpan,gainTicks,cutoff,riseTicks]
  rw [ite_eq_left hi]
  by_cases fits : f.rise ≤ w.stop - w.start ∧ f.fall ≤ w.stop - w.start
  · rw [Nat.min_eq_left fits.1,Nat.min_eq_left fits.2]
    split <;> omega
  · omega

/-- Constant linear volume per occurrence. Nonpositive settings mute the voice. -/
def scaledGain (f : Fade) (w : Window) (volume : Rat) (tick : Nat) :=
  if 0 < volume then f.gain w tick * volume else 0

/-- Convert an inclusive output threshold to a threshold on the fade curve.
A muted voice cannot reach a positive threshold since fade gain never exceeds one. -/
def levelFor (volume threshold : Rat) : Rat :=
  if 0 < volume then threshold / volume else if threshold ≤ 0 then 0 else 2

theorem levelFor_iff (f : Fade) (w : Window) (volume threshold : Rat) (tick : Nat) :
    levelFor volume threshold ≤ f.gain w tick ↔
      threshold ≤ f.scaledGain w volume tick := by
  unfold levelFor scaledGain
  by_cases pos : 0 < volume
  · rw [ite_eq_left pos,ite_eq_left pos]
    have cancel := Rat.div_mul_cancel (a := threshold) (b := volume) (by grind)
    constructor
    · intro le
      simpa only [cancel] using Rat.mul_le_mul_of_nonneg_right le (show 0 ≤ volume by grind)
    · intro le
      apply Rat.le_of_mul_le_mul_right _ pos
      rw [cancel]
      exact le
  · have := f.gain_bounds w tick
    rw [ite_eq_right pos,ite_eq_right pos]
    split <;> grind

theorem scaledGain_mono (f : Fade) (w : Window) {a b : Rat} (le : a ≤ b) (t : Nat) :
    f.scaledGain w a t ≤ f.scaledGain w b t := by
  unfold scaledGain
  have gain := (f.gain_bounds w t).1
  by_cases pos : 0 < a
  · rw [ite_eq_left pos,ite_eq_left (show 0 < b by grind)]
    exact Rat.mul_le_mul_of_nonneg_left le gain
  rw [ite_eq_right pos]
  split
  · exact Rat.mul_nonneg gain (by grind)
  · exact Rat.le_refl

/-- Count played ticks at or above an inclusive output threshold. -/
def outputTicks (f : Fade) (w : Window) (volume threshold : Rat) (played : Nat) :=
  f.gainTicks w (levelFor volume threshold) played

theorem outputTicks_mono (f : Fade) (w : Window) {a b : Rat} (le : a ≤ b)
    (threshold : Rat) (played : Nat) :
    f.outputTicks w a threshold played ≤ f.outputTicks w b threshold played := by
  let start := fun v => w.start + f.riseTicks w (levelFor v threshold)
  let count := fun v => f.outputTicks w v threshold played
  have incl (t : Nat) (lo : start a ≤ t) (hi : t < start a + count a) :
      start b ≤ t ∧ t < start b + count b := by
    obtain ⟨on,before,enough⟩ := (f.gainTicks_iff w _ played t).mp ⟨lo,hi⟩
    exact (f.gainTicks_iff w _ played t).mpr ⟨on,before,(f.levelFor_iff w b threshold t).mpr
      (Rat.le_trans ((f.levelFor_iff w a threshold t).mp enough) (f.scaledGain_mono w le t))⟩
  change count a ≤ count b
  by_cases pos : 0 < count a
  · have := incl (start a) (by omega) (by omega)
    have := incl (start a + count a - 1) (by omega) (by omega)
    omega
  omega

end Fade

/-- Sample only surviving voices. A silent tick still occupies the voice. -/
def VoicePool.gains {T : Type} (trace : List (VoicePool.Frame T))
    (fade : VoicePool.Voice T → Fade) (tick : Nat) :=
  (VoicePool.snapshot trace tick).map fun v => (v,(fade v).gain v.slot tick)

theorem VoicePool.gains_voices {T : Type} (trace : List (VoicePool.Frame T))
    (fade : VoicePool.Voice T → Fade) (tick : Nat) :
    (VoicePool.gains trace fade tick).map Prod.fst = VoicePool.snapshot trace tick := by
  simp [VoicePool.gains,Function.comp_def]

namespace VoicePool

variable {T I : Type} [DecidableEq I] (pool : VoicePool T) (bus : I)
  (bookings : List (Booking I T)) (fade : Voice T → Fade) (level : Voice T → Rat)

/-- Count qualifying ticks for each original booking in an existing frame trace. -/
def traceGainDurations (trace : List (Frame T)) :=
  (traceDurations bus bookings trace).map fun (v,n) => (v,(fade v).gainTicks v.slot (level v) n)

theorem traceGainDurations_order (trace : List (Frame T)) :
    (traceGainDurations bus bookings fade level trace).map Prod.fst = requests bus bookings := by
  rw [traceGainDurations,List.map_map,← traceDurations_order bus bookings trace]
  rfl

theorem Follows.gainDurations_iff {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
    {v : Voice T} {n : Nat}
    (mem : (v,n) ∈ traceGainDurations bus bookings fade level trace) (tick : Nat) :
    let first := v.slot.start + (fade v).riseTicks v.slot (level v)
    first ≤ tick ∧ tick < first + n ↔
      v ∈ snapshot trace tick ∧ level v ≤ (fade v).gain v.slot tick := by
  obtain ⟨⟨w,k⟩,played,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ((fade w).gainTicks_iff w.slot (level w) k tick).trans ?_
  rw [path.duration_iff bus bookings played]
  have bound := (traceDuration_spec bus bookings trace (fun f h u lost =>
    path.source (by simp) f h u (List.mem_append_right _ lost)) played).2.1
  have ordered := w.slot.ordered
  simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
  grind

/-- Count ticks that reached the chosen gain before rejection, interruption or completion. -/
def gainDurations :=
  (pool.durations bus bookings).map fun (v,n) => (v,(fade v).gainTicks v.slot (level v) n)

theorem gainDurations_iff {v : Voice T} {n : Nat}
    (mem : (v,n) ∈ pool.gainDurations bus bookings fade level) (tick : Nat) :
    let first := v.slot.start + (fade v).riseTicks v.slot (level v)
    first ≤ tick ∧ tick < first + n ↔
      v ∈ pool.playingAt bus bookings tick ∧ level v ≤ (fade v).gain v.slot tick :=
  (pool.follows_frames bus bookings).gainDurations_iff bus bookings fade level mem tick

/-- A per-occurrence minimum suitable for minimumFor and Scenario.minimum. -/
def gainMinimum (need : Voice T → Nat) (v : Voice T) :=
  (fade v).requiredTicks v.slot (level v) (need v)

theorem meets_gainMinimum_iff (need : Voice T → Nat) :
    pool.Meets bus bookings (gainMinimum fade level need) ↔
      ∀ entry ∈ pool.gainDurations bus bookings fade level, need entry.1 ≤ entry.2 := by
  rw [← shortfalls_empty_iff,shortfalls,List.filter_eq_nil_iff,gainDurations,List.forall_mem_map]
  apply forall_congr'
  rintro ⟨v,n⟩
  apply forall_congr'
  intro m
  have bound := (pool.duration_spec bus bookings m).2.1
  have eq : gainMinimum fade level need v ≤ n ↔ need v ≤ (fade v).gainTicks v.slot (level v) n :=
    (fade v).requiredTicks_iff v.slot (level v) (need v) n bound
  simpa using eq

end VoicePool

end Gamelib
