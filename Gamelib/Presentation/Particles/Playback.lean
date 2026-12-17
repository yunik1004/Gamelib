import Gamelib.Core.Foundation.Sum
import Gamelib.Time.Spacetime.Basic
import Gamelib.Presentation.Particles.Emitter

namespace Gamelib.Particle

variable {I : Type}

variable (effects : List (Emitter I)) (cost : I → Nat)

/-- Sample one tick without building the schedule. -/
def loadAt (tick : Nat) :=
  (effects.map fun e => cost e.id * e.live tick).sum

private def loadAtTR (tick : Nat) :=
  sumBy (fun e => cost e.id * e.live tick) effects

@[csimp] private theorem loadAt_fast : @loadAt = @loadAtTR := rfl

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

/-- Multiple cancellation requests use the earliest exclusive cutoff.
The surviving emitters retain their original order. -/
theorem stopAt_stopAt (a b : Nat) :
    stopAt (stopAt effects a) b = stopAt effects (min a b) := by
  induction effects with
  | nil => rfl
  | cons e es ih =>
    simp only [stopAt,List.filter_cons] at *
    by_cases ha : e.start < a <;> by_cases hb : e.start < b <;>
      simp [ha,hb,Nat.lt_min,show (e.stopAt a).start = e.start from rfl,
        Emitter.stopAt_stopAt,ih]

end Gamelib.Particle
