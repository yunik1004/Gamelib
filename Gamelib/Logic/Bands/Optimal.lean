import Gamelib.Core.EraseIndices
import Gamelib.Core.Memo
import Gamelib.Logic.Bands.Coverage
import Gamelib.Logic.Bands.Repair
import Gamelib.Core.IndexedSearch
import Gamelib.Logic.Bands.Weighted

/-! Choose independent settings that reject the fewest rows across all keys. -/

namespace Gamelib.Band

variable {K O : Type} (limits : List (K × Band O))

/-- Zero-based positions of rejected restrictions, in input order. -/
def rejectedIndices (values : K → Nat) :=
  indicesWhere (fun row => !(row.2.accepts (values row.1))) limits

private def score (values : K → Nat) :=
  limits.countP fun row => row.2.accepts (values row.1)

private theorem total (values : K → Nat) :
    (rejectedIndices limits values).length + score limits values = limits.length := by
  rw [rejectedIndices, indicesWhere_length, score]
  induction limits with
  | nil => rfl
  | cons p xs ih =>
    cases h : p.2.accepts (values p.1) <;> simp [h] <;> omega

variable [DecidableEq K] [Hashable K]

/-- Pick the least value satisfying the most rows for each key. Missing keys yield zero. -/
@[noinline] def bestSettings : Memoized K Nat := bestWeightedSettings (fun _ => 1) limits

@[simp] theorem bestSettings_eq (k : K) : (bestSettings limits).run k = bestValue (atKey limits k) :=
  bestWeightedSettings_eq (fun _ => 1) limits k

/-- One minimum set of zero-based positions to delete. Duplicate rows count separately. -/
def minimumRemovals := rejectedIndices limits (bestSettings limits).run

private theorem best_score (values : K → Nat) :
    score limits values ≤ score limits (bestSettings limits).run := by
  simpa only [satisfiedWeight_one,score,bestSettings] using bestWeightedSettings_spec (fun _ => 1) limits values

omit [DecidableEq K] [Hashable K] in
theorem rejectedIndices_length_add_weight (values : K → Nat) :
    (rejectedIndices limits values).length + satisfiedWeight (fun _ => 1) limits values =
      limits.length := by
  rw [satisfiedWeight_one]
  exact total limits values

/-- No assignment rejects fewer rows. -/
theorem minimumRemovals_le (values : K → Nat) :
    (minimumRemovals limits).length ≤ (rejectedIndices limits values).length := by
  unfold minimumRemovals
  have := best_score limits values
  have := total limits values
  have := total limits (bestSettings limits).run
  omega

/-- A position is selected precisely when its row rejects the chosen value. -/
theorem mem_minimumRemovals_iff (i : Nat) :
    i ∈ minimumRemovals limits ↔ ∃ p, limits[i]? = some p ∧
      p.2.accepts ((bestSettings limits).run p.1) = false := by
  simp [minimumRemovals,rejectedIndices,mem_indicesWhere]

/-- Keeping the accepted rows gives a feasible table. -/
theorem bestSettings_feasible :
    Feasible (limits.filter fun p => p.2.accepts ((bestSettings limits).run p.1)) :=
  ⟨(bestSettings limits).run, fun _ _ h => (List.mem_filter.mp h).2⟩

/-- Every feasible sublist omits at least as many rows as the chosen repair. -/
theorem feasible_sublist_bound {kept : List (K × Band O)}
    (sub : kept.Sublist limits) (ok : Feasible kept) :
    kept.length + (minimumRemovals limits).length ≤ limits.length := by
  obtain ⟨values,h⟩ := ok
  have le : kept.length ≤ score limits values := by
    have eq : score kept values = kept.length :=
      List.countP_eq_length.mpr fun ⟨k,r⟩ m => h k r m
    rw [← eq,score,score,List.countP_eq_length_filter,List.countP_eq_length_filter]
    exact (sub.filter _).length_le
  have := total limits values
  have := minimumRemovals_le limits values
  omega

-- Pass the prepared lookup to the scan once, outside the filter predicate.
private def acceptedRows (rows : List (K × Band O)) (values : K → Nat) :=
  rows.filter fun p => p.2.accepts (values p.1)

/-- Keep a longest feasible sublist in input order. Resolve ties by choosing
the smallest optimal setting for each key, as in `bestSettings`. -/
def maximumFeasible := acceptedRows limits (bestSettings limits).run

theorem maximumFeasible_sublist : (maximumFeasible limits).Sublist limits :=
  List.filter_sublist

theorem maximumFeasible_feasible : Feasible (maximumFeasible limits) :=
  bestSettings_feasible limits

/-- Each input position contributes exactly once, either to the retained rows
or to the list of rejected positions. -/
theorem maximumFeasible_length :
    (maximumFeasible limits).length + (minimumRemovals limits).length = limits.length := by
  have h := total limits (bestSettings limits).run
  rw [score,List.countP_eq_length_filter,Nat.add_comm] at h
  exact h

/-- No feasible sublist retains more rows. -/
theorem maximumFeasible_longest {kept : List (K × Band O)}
    (sub : kept.Sublist limits) (ok : Feasible kept) :
    kept.length ≤ (maximumFeasible limits).length := by
  have := feasible_sublist_bound limits sub ok
  have := maximumFeasible_length limits
  omega

@[simp] theorem maximumFeasible_eq_self_iff : maximumFeasible limits = limits ↔ Feasible limits := by
  constructor
  · intro h
    exact h ▸ maximumFeasible_feasible limits
  · intro ok
    exact (maximumFeasible_sublist limits).eq_of_length_le
      (maximumFeasible_longest limits (.refl _) ok)

@[simp] theorem maximumFeasible_idempotent :
    maximumFeasible (maximumFeasible limits) = maximumFeasible limits :=
  (maximumFeasible_eq_self_iff _).mpr (maximumFeasible_feasible limits)

/-- Applying the entire deletion list to the original positions retains exactly
the same rows as the direct scan, including repeated rows. -/
theorem maximumFeasible_eq :
    maximumFeasible limits = eraseIndices limits (minimumRemovals limits) := by
  simp [minimumRemovals,rejectedIndices,eraseIndices_indicesWhere,maximumFeasible,acceptedRows]

end Gamelib.Band
