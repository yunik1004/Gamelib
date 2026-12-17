import Gamelib.Core.Foundation.Types
import Gamelib.Space.Rigid

/-! Measure transmission across closed world-space boxes. -/

namespace Gamelib

/-- A closed world-space box and the fraction of linear gain retained
when the direct path intersects it. -/
structure AudioBarrier where
  bounds : Box3
  transmission : Rat
  valid : bounds.valid := by decide +kernel
  range : 0 ≤ transmission ∧ transmission ≤ 1 := by decide +kernel
  deriving DecidableEq, Repr

namespace AudioBarrier
variable (walls : List AudioBarrier) (a b : Vector3)

/-- Report one interval per intersected list entry in input order.
Touching an endpoint or grazing a face counts as an intersection. -/
def crossings : List (AudioBarrier × Interval Rat) :=
  walls.filterMap fun w => (w.bounds.clipSegment a b).map (w,·)

theorem crossing_iff (w : AudioBarrier) (t : Rat) :
    (∃ span, (w,span) ∈ crossings walls a b ∧ span.contains t) ↔
      w ∈ walls ∧ 0 ≤ t ∧ t ≤ 1 ∧ w.bounds.ContainsPoint (a.lerp b t) := by
  rw [← Box3.clipSegment_iff]
  simp only [crossings,List.mem_filterMap,Option.map_eq_some_iff,Prod.mk.injEq]
  grind

/-- Apply each intersected barrier once. Repeated entries stack. -/
def transmissionGain : Rat :=
  ((crossings walls a b).map fun x => x.1.transmission).prod

theorem transmission_bounds :
    0 ≤ transmissionGain walls a b ∧ transmissionGain walls a b ≤ 1 := by
  unfold transmissionGain
  induction crossings walls a b with
  | nil => exact ⟨by decide,by decide⟩
  | cons row rest ih =>
    simp only [List.map_cons,List.prod_cons]
    refine ⟨Rat.mul_nonneg row.1.range.1 ih.1,?_⟩
    have h := Rat.mul_le_mul_of_nonneg_right row.1.range.2 ih.1
    rw [Rat.one_mul] at h
    exact Rat.le_trans h ih.2

theorem transmission_cons (w : AudioBarrier) :
    transmissionGain (w::walls) a b =
      (if (w.bounds.clipSegment a b).isSome then w.transmission else 1) *
        transmissionGain walls a b := by
  simp only [transmissionGain,crossings,List.filterMap_cons]
  cases w.bounds.clipSegment a b <;> simp [Rat.one_mul]

-- Accumulate gain without storing crossings or recursing over their product.
private def transmit (a b : Vector3) (gain : Rat) (w : AudioBarrier) : Rat :=
  if (w.bounds.clipSegment a b).isSome then gain * w.transmission else gain

private def transmissionGainTR : Rat := walls.foldl (transmit a b) 1

@[csimp] private theorem transmissionGain_eq : transmissionGain = transmissionGainTR := by
  funext walls a b
  have aux (gain : Rat) :
      walls.foldl (transmit a b) gain = gain * transmissionGain walls a b := by
    induction walls generalizing gain with
    | nil => simp [transmissionGain,crossings,Rat.mul_one]
    | cons w ws ih =>
      rw [List.foldl_cons,ih,transmission_cons,transmit]
      split <;> simp [Rat.mul_assoc]
  simpa [transmissionGainTR,Rat.one_mul] using (aux 1).symm

theorem transmission_append (more : List AudioBarrier) :
    transmissionGain (walls ++ more) a b =
      transmissionGain walls a b * transmissionGain more a b := by
  induction walls with
  | nil => simp [transmissionGain,crossings,Rat.one_mul]
  | cons w ws ih =>
    rw [List.cons_append,transmission_cons,ih,transmission_cons,Rat.mul_assoc]

theorem transmission_append_le (more : List AudioBarrier) :
    transmissionGain (walls ++ more) a b ≤ transmissionGain walls a b := by
  rw [transmission_append]
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left
    (transmission_bounds more a b).2 (transmission_bounds walls a b).1

theorem transmission_reverse :
    transmissionGain walls a b = transmissionGain walls b a := by
  have rev (p q : Vector3) (t : Rat) : p.lerp q t = q.lerp p (1-t) := by
    simp only [Vector3.lerp,Vector3.mk.injEq]
    grind
  have flip (w : AudioBarrier) (p q : Vector3) (hit : (w.bounds.clipSegment p q).isSome) :
      (w.bounds.clipSegment q p).isSome := by
    obtain ⟨t,lo,hi,inside⟩ := (w.bounds.clipSegment_isSome p q).mp hit
    rw [rev] at inside
    exact (w.bounds.clipSegment_isSome q p).mpr ⟨1-t,by grind,by grind,inside⟩
  induction walls with
  | nil => simp [transmissionGain,crossings]
  | cons w ws ih =>
    rw [transmission_cons,transmission_cons,ih]
    have eq : (w.bounds.clipSegment a b).isSome ↔ (w.bounds.clipSegment b a).isSome :=
      ⟨flip w a b,flip w b a⟩
    simp only [eq]

end AudioBarrier

end Gamelib
