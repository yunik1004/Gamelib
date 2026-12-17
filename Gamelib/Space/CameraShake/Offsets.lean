import Gamelib.Physics.Motion
import Gamelib.Time.Capacity.Peak.Score

/-! Schedule screen offsets, combine simultaneous shake and check displacement limits. -/

namespace Gamelib.CameraShake
open Motion

variable {I : Type} (camera : I)

/-- Schedule successive signed screen offsets. Zero-length holds take no time. -/
def play (start : Nat) : List (Nat × Point) → List (Booking I Point)
  | [] => []
  | (hold,p) :: rest =>
    let tail := play (start + hold) rest
    if h : 0 < hold then ⟨camera,p,⟨start,start + hold,by omega⟩⟩ :: tail else tail

private def schedule (acc : List (Booking I Point)) (start : Nat) :
    List (Nat × Point) → List (Booking I Point)
  | [] => acc.reverse
  | (hold,p) :: rest =>
    let stop := start + hold
    let next := if h : 0 < hold then ⟨camera,p,⟨start,stop,by unfold stop; omega⟩⟩ :: acc else acc
    schedule next stop rest

private theorem schedule_eq (acc : List (Booking I Point)) (start : Nat) (holds : List (Nat × Point)) :
    schedule camera acc start holds = acc.reverse ++ play camera start holds := by
  induction holds generalizing acc start with
  | nil => simp [schedule,play]
  | cons head rest ih =>
    obtain ⟨hold,p⟩ := head
    rw [schedule,play]
    by_cases pos : 0 < hold <;> simp [ih,pos]

private def playFast (start : Nat) (holds : List (Nat × Point)) :=
  schedule camera [] start holds

@[csimp] private theorem play_fast : @play = @playFast := by
  funext I camera start holds
  simp [playFast,schedule_eq]

/-- Add displacements before measuring their length. -/
def mix (xs : List Point) : Point := ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)

-- Sum both coordinates in one pass without allocating coordinate lists.
private def accumulate (x y : Int) : List Point → Point
  | [] => (x,y)
  | p :: ps => accumulate (x + p.1) (y + p.2) ps

private theorem accumulate_eq (x y : Int) (xs : List Point) :
    accumulate x y xs = (x + (xs.map Prod.fst).sum,y + (xs.map Prod.snd).sum) := by
  induction xs generalizing x y with
  | nil => simp [accumulate]
  | cons p ps ih => simp [accumulate,ih,Int.add_assoc]

private def mixFast := accumulate 0 0

@[csimp] private theorem mix_fast : mix = mixFast := by
  funext xs
  simp [mix,mixFast,accumulate_eq]

/-- Combine two batches by adding their signed displacements. -/
theorem mix_append (xs ys : List Point) :
    mix (xs ++ ys) = ((mix xs).1 + (mix ys).1,(mix xs).2 + (mix ys).2) := by
  simp [mix,List.sum_append]

def squared (p : Point) := p.1.natAbs ^ 2 + p.2.natAbs ^ 2

variable [DecidableEq I] (plan : List (Booking I Point))

def offset (t : Nat) := mix (Capacity.activeAt camera plan t)

/-- Independent schedules combine at the same absolute tick. -/
theorem offset_append (other : List (Booking I Point)) (t : Nat) :
    offset camera (plan ++ other) t =
      ((offset camera plan t).1 + (offset camera other t).1,
       (offset camera plan t).2 + (offset camera other t).2) := by
  simp only [offset,Capacity.activeAt,List.filter_append,List.map_append,mix_append]

/-- Apply shake after projection. Pass false for layers fixed to the screen. -/
def project (enabled moves : Bool) (t : Nat) (p : Point) : Point :=
  if enabled && moves then
    let d := offset camera plan t
    (p.1 + d.1,p.2 + d.2)
  else p

theorem fixed (enabled moves : Bool) (t : Nat) (p : Point)
    (off : enabled = false ∨ moves = false) :
    project camera plan enabled moves t p = p := by
  rcases off with h | h <;> simp [project,h]

/-- The first tick attaining the largest squared displacement, including idle time. -/
def peakTick := Capacity.peakTimeBy camera plan (fun xs => squared (mix xs))

theorem peakTick_spec (t : Nat) :
    squared (offset camera plan t) ≤ squared (offset camera plan (peakTick camera plan)) ∧
    (squared (offset camera plan t) = squared (offset camera plan (peakTick camera plan)) →
      peakTick camera plan ≤ t) :=
  Capacity.peakBy_spec camera plan (fun xs => squared (mix xs)) t

/-- Audit the authored motion with shake enabled. Equality at the radius is allowed. -/
def firstExcess? (radius : Nat) :=
  Capacity.firstFailure? camera plan (fun xs => decide (squared (mix xs) ≤ radius ^ 2))

theorem firstExcess_spec (radius : Nat) :
    match firstExcess? camera plan radius with
    | none => ∀ t, squared (offset camera plan t) ≤ radius ^ 2
    | some t => radius ^ 2 < squared (offset camera plan t) ∧
        ∀ u < t, squared (offset camera plan u) ≤ radius ^ 2 := by
  have h := Capacity.firstFailure_spec camera plan (fun xs => decide (squared (mix xs) ≤ radius ^ 2))
  unfold firstExcess? offset
  split <;> rename_i e <;> rw [e] at h <;> simpa using h

/-- First tick strictly outside the radius. Equality at the boundary passes. -/
theorem firstExcess_first (radius : Nat) :
    Capacity.FirstAt (fun t => radius ^ 2 < squared (offset camera plan t))
      (firstExcess? camera plan radius) :=
  (Capacity.firstFailure_first camera plan
    (fun xs => decide (squared (mix xs) ≤ radius ^ 2))).congr (by simp [offset])

end Gamelib.CameraShake
