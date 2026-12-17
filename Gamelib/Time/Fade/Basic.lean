import Gamelib.Core.Ramp
import Gamelib.Time.Schedule.Window

/-! Sample exact linear fades, including overlapping ramps and matched crossfades. -/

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

/-- A zero-duration fade completes immediately, even at tick zero. -/
@[simp] theorem progress_zero_duration (elapsed : Nat) : progress 0 elapsed = 1 := by
  simp [progress]

/-- A positive-duration fade follows the same fraction as a sampled linear ramp. -/
theorem progress_eq_fraction {duration : Nat} (positive : 0 < duration) (elapsed : Nat) :
    progress duration elapsed = Ramp.fraction duration elapsed := by
  unfold progress
  split
  · rename_i done
    exact (Ramp.fraction_of_le positive done).symm
  · rw [Ramp.fraction_of_pos positive,Nat.min_eq_left (by omega)]

theorem progress_bounds (duration elapsed : Nat) :
    0 ≤ progress duration elapsed ∧ progress duration elapsed ≤ 1 := by
  cases duration with
  | zero => rw [progress_zero_duration]; decide
  | succ d => rw [progress_eq_fraction (by omega)]; exact Ramp.fraction_bounds _ _

theorem progress_mono (duration : Nat) {i j : Nat} (le : i ≤ j) :
    progress duration i ≤ progress duration j := by
  cases duration with
  | zero => simp
  | succ d =>
    rw [progress_eq_fraction (by omega),progress_eq_fraction (by omega)]
    exact Ramp.fraction_mono _ le

theorem progress_eq_one_iff (duration elapsed : Nat) :
    progress duration elapsed = 1 ↔ duration ≤ elapsed := by
  cases duration with
  | zero => simp
  | succ d => rw [progress_eq_fraction (by omega),Ramp.fraction_eq_one_iff]; omega

/-- Shorten a ramp and scale its peak to preserve the original speed through the cut. -/
theorem progress_scale (duration last elapsed : Nat) (le : elapsed ≤ last) :
    progress (min duration last) elapsed * progress duration last =
      progress duration elapsed := by
  by_cases done : duration ≤ last
  · simp [Nat.min_eq_left done,progress,done,Rat.mul_one]
  rw [Nat.min_eq_right (by omega)]
  by_cases finish : last ≤ elapsed
  · have := Nat.le_antisymm le finish
    subst elapsed
    simp [progress,Rat.one_mul]
  have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr (show 0 < last by omega))
  simp only [progress,ite_eq_right finish,ite_eq_right done,
    ite_eq_right (show ¬ duration ≤ elapsed by omega)]
  rw [Rat.div_def (last : Rat),← Rat.mul_assoc,Rat.div_mul_cancel nz,← Rat.div_def]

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

private theorem progress_step (d n : Nat) :
    progress d n + progress d (n+2) ≤ progress d (n+1) + progress d (n+1) := by
  by_cases full : d ≤ n+1
  · have := (progress_bounds d n).2
    have mid : progress d (n+1) = 1 := by simp [progress,full]
    have last : progress d (n+2) = 1 := by simp [progress,show d ≤ n+2 by omega]
    grind
  have last : progress d (n+2) = ((n+2 : Nat) : Rat) / d := by
    unfold progress
    split
    · rw [show n+2 = d by omega,Rat.div_def,Rat.mul_inv_cancel]
      exact Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
    · rfl
  rw [last,progress,ite_eq_right (by omega),progress,ite_eq_right full]
  simp only [Rat.div_def,Rat.natCast_add,Rat.add_mul]
  grind

private theorem falling (stop d t : Nat) (len : d ≤ stop) (on : t < stop) :
    (if d = 0 then (1 : Rat) else 1 - progress d (t - (stop-d))) =
      progress d (stop-t) := by
  by_cases zero : d = 0
  · simp [zero,progress]
  rw [ite_eq_right zero]
  by_cases early : t ≤ stop-d
  · simp [progress,show t-(stop-d) = 0 by omega,show d ≤ stop-t by omega,
      show ¬d ≤ 0 by omega,Rat.div_def,Rat.zero_mul,show (1 : Rat) - 0 = 1 by decide +kernel]
  rw [progress,ite_eq_right (by omega),progress,ite_eq_right (by omega)]
  have sum : (((t-(stop-d) : Nat) : Rat) + ((stop-t : Nat) : Rat)) = (d : Rat) := by
    rw [← Rat.natCast_add,show t-(stop-d)+(stop-t) = d by omega]
  have eq := congrArg (fun x : Rat => x * (d : Rat)⁻¹) sum
  have nz : (d : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
  simp only [Rat.add_mul,Rat.mul_inv_cancel _ nz] at eq
  simp only [Rat.div_def]
  grind

theorem ramps (f : Fade) (w : Window) (t : Nat) (a : w.start ≤ t) (b : t < w.stop) :
    f.gain w t = min (progress (min f.rise (w.stop-w.start)) (t-w.start))
      (progress (min f.fall (w.stop-w.start)) (w.stop-t)) := by
  rw [gain,ite_eq_left (by simp [Window.active,a,b])]
  exact congrArg (min _) (falling _ _ _ (by omega) b)

/-- On three consecutive active ticks, the second gain increment cannot exceed the first. -/
theorem gain_concave (f : Fade) (w : Window) (t : Nat) (a : w.start ≤ t) (b : t+2 < w.stop) :
    f.gain w t + f.gain w (t+2) ≤ f.gain w (t+1) + f.gain w (t+1) := by
  rw [ramps f w t a (by omega),ramps f w (t+2) (by omega) b,
    ramps f w (t+1) (by omega) (by omega)]
  have up := progress_step (min f.rise (w.stop-w.start)) (t-w.start)
  have down := progress_step (min f.fall (w.stop-w.start)) (w.stop-(t+2))
  rw [show t-w.start+2 = t+2-w.start by omega,show t-w.start+1 = t+1-w.start by omega] at up
  rw [show w.stop-(t+2)+2 = w.stop-t by omega,
    show w.stop-(t+2)+1 = w.stop-(t+1) by omega] at down
  simp only [Rat.min_def]
  grind

end Fade

end Gamelib
