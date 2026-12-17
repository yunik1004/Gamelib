import Gamelib.Presentation.Representation.Basic
import Gamelib.Time.Spacetime.Basic

namespace Gamelib.Animation
variable {P : Type}

/-- Count entries into a visible state. Holding that state across frames counts once. -/
def pulses (clip : Animation Nat P) (visible : P → Bool) : Nat :=
  let states := clip.frames.map (visible ·.event)
  ((false :: states).zip states).countP fun (before,after) => !before && after

/-- Full clips begin at tick zero, with distinct keys strictly before the end. -/
def fits (clip : Animation Nat P) (duration frameCount : Nat) : Bool :=
  let times := clip.frames.map Timed.atTime
  times.length == frameCount && times.head? == some 0 &&
    (times.zip (times.drop 1)).all (fun (a,b) => a < b) && times.all (· < duration)

private def pulseCount (visible : P → Bool) (prev : Bool) (n : Nat) : Timeline Nat P → Nat
  | [] => n
  | f :: fs =>
    let next := visible f.event
    pulseCount visible next (if !prev && next then n+1 else n) fs

private theorem pulseCount_eq (visible : P → Bool) (prev : Bool) (n : Nat)
    (fs : Timeline Nat P) :
    pulseCount visible prev n fs =
      let states := fs.map (visible ·.event)
      n + ((prev :: states).zip states).countP fun (a,b) => !a && b := by
  induction fs generalizing prev n with
  | nil => simp [pulseCount]
  | cons f fs ih =>
    simp only [pulseCount,ih,List.map_cons,List.zip_cons_cons,List.countP_cons]
    split <;> omega

private def pulsesFast (clip : Animation Nat P) (visible : P → Bool) :=
  pulseCount visible false 0 clip.frames

@[csimp] private theorem pulses_fast : @pulses = @pulsesFast := by
  funext P clip visible
  simp [pulses,pulsesFast,pulseCount_eq]

private def checkTail (duration prev : Nat) : Nat → Timeline Nat P → Bool
  | 0, [] => true
  | n+1, f :: fs =>
    if prev < f.atTime ∧ f.atTime < duration then checkTail duration f.atTime n fs
    else false
  | _, _ => false

private theorem checkTail_eq (duration prev n : Nat) (fs : Timeline Nat P) :
    checkTail duration prev n fs =
      let times := fs.map Timed.atTime
      times.length == n && ((prev :: times).zip times).all (fun (a,b) => a < b) &&
        times.all (· < duration) := by
  induction fs generalizing prev n with
  | nil => cases n <;> simp [checkTail]
  | cons f fs ih =>
    cases n with
    | zero => simp [checkTail]
    | succ n =>
      apply Bool.eq_iff_iff.mpr
      simp [checkTail,ih]
      grind

private def fitsFast (clip : Animation Nat P) (duration frameCount : Nat) :=
  match frameCount, clip.frames with
  | n+1, f :: fs =>
    if f.atTime = 0 ∧ f.atTime < duration then checkTail duration f.atTime n fs
    else false
  | _, _ => false

@[csimp] private theorem fits_fast : @fits = @fitsFast := by
  funext P clip duration frameCount
  cases clip with
  | mk frames =>
    cases frames <;> cases frameCount <;>
      apply Bool.eq_iff_iff.mpr <;> simp [fits,fitsFast,checkTail_eq] <;> grind

end Gamelib.Animation
