import Gamelib.Time.Fade.Basic

/-! Count ticks at or above a level and find windows strictly above a threshold. -/

namespace Gamelib.Fade

/-- First tick at or above a level. Levels at or below zero pass immediately. -/
theorem le_progress_iff (d n : Nat) (level : Rat) (hi : level ≤ 1) :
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
  rw [enough,le_progress_iff _ _ level hi]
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

end Gamelib.Fade
