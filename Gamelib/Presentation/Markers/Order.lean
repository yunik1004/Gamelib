import Gamelib.Time.Spacetime.Order

namespace Gamelib.Timed
variable {E : Type}

/-- Sorting emitted events by tick retains the original declaration order
among markers that emit once at the same tick. -/
theorem filter_emissions {M : Type} (markers : Timeline M E)
    (emitOne : Timed M E → Timeline Nat E) (start stop t : Nat) (hit : M → Bool)
    (spec : ∀ m, (emitOne m).filter (·.atTime == t) =
      if start ≤ t ∧ t < stop ∧ hit m.atTime then [⟨t,m.event⟩] else []) :
    ((markers.flatMap emitOne).mergeSort Timed.noLater).filter (·.atTime == t) =
      if start ≤ t ∧ t < stop then
        (markers.filter fun m => hit m.atTime).map fun m => ⟨t,m.event⟩
      else [] := by
  rw [Timed.filter_sort,List.filter_flatMap]
  simp only [spec]
  have eq :
      (markers.flatMap fun m => if start ≤ t ∧ t < stop ∧ hit m.atTime
        then [Timed.mk t m.event] else []) =
        if start ≤ t ∧ t < stop then
          (markers.filter fun m => hit m.atTime).map fun m => ⟨t,m.event⟩
        else [] := by
    induction markers with
    | nil => simp
    | cons m ms ih =>
      rw [List.flatMap_cons,ih,List.filter_cons]
      split <;> split <;> simp_all <;> grind
  rw [eq]
  split
  · apply List.mergeSort_of_pairwise
    rw [List.pairwise_map]
    exact List.pairwise_of_forall_mem_list fun _ _ _ _ => by simp [Timed.noLater]
  · simp

end Gamelib.Timed
