import Gamelib.Core.IndexedSearch
import Gamelib.Core.NatRange
import Gamelib.Time.VoiceLimits.Conflict

/-! Minimize the number of scene checks to revise for one shared voice capacity. -/

namespace Gamelib.VoicePool.Limits

variable (checks : List Limits)

/-- Zero-based positions of all checks that fail at this capacity, in input order.
Repeated checks retain their separate positions. -/
def failedAt (k : Nat) : List Nat :=
  indicesWhere (fun c => !c.passes k) checks

theorem mem_failedAt (k i : Nat) :
    i ∈ failedAt checks k ↔ ∃ c, checks[i]? = some c ∧ ¬ c.passes k := by
  simp [failedAt,mem_indicesWhere]

theorem failedAt_sublist (k : Nat) : (failedAt checks k).Sublist (List.range checks.length) := by
  exact indicesWhere_sublist _ checks

private def misses (k : Nat) := checks.countP fun c => !c.passes k

private theorem failedAt_length (k : Nat) : (failedAt checks k).length = misses checks k := by
  exact indicesWhere_length _ checks

private def peak := checks.foldl (fun high c => max high c.below.size) 0

private theorem stable {k m : Nat} (hk : peak checks ≤ k) (hm : peak checks ≤ m) :
    misses checks k = misses checks m := by
  apply List.countP_congr
  intro c mem
  have le : c.below.size ≤ peak checks := by
    have h := List.le_max?_getD_of_mem (k := 0)
      (List.mem_map_of_mem (f := fun c : Limits => c.below.size) mem)
    unfold peak
    rw [← List.foldl_map (g := max) (f := fun c : Limits => c.below.size),List.foldl_max]
    omega
  rw [c.passes_of_peak (Nat.le_trans le hk),c.passes_of_peak (Nat.le_trans le hm)]

private def first : CapacityMatch → Nat
  | .exact k | .atLeast k => k

variable (required : Limits) (recorded : CapacityMatch)

private def span : CapacityMatch → Nat
  | .exact _ => 1
  | .atLeast n =>
    if required.atPeak then max required.below.size (peak checks) - n + 1
    else required.below.size - n

private def cost (k : Nat) : Option Nat :=
  if required.passes k then some (misses checks k) else none

/-- Keep the required check and recording fixed. Choose the capacity with
the fewest failing optional checks, breaking ties by smaller capacity.
Skip forbidden sizes and stop at the first zero-cost match. Return indices
into `checks` or `none` if the fixed requirements conflict. -/
def bestRepairKeeping (checks : List Limits) (required : Limits)
    (recorded : CapacityMatch := .atLeast 0) : Option (Nat × List Nat) :=
  (NatRange.minCost? (cost checks required) (first recorded) (span checks required recorded)).map
    fun k => (k,failedAt checks k)

private theorem represent (k : Nat) (ok : recorded.accepts k) (pass : required.passes k) :
    ∃ m, first recorded ≤ m ∧ m < first recorded + span checks required recorded ∧
      m ≤ k ∧ cost checks required m = some (misses checks k) := by
  cases recorded with
  | exact n =>
    simp [CapacityMatch.accepts] at ok
    subst n
    exact ⟨k,by simp [first,span,cost,pass]⟩
  | atLeast n =>
    have low : n ≤ k := of_decide_eq_true ok
    let top := max required.below.size (peak checks)
    simp only [first,span]
    by_cases closed : required.atPeak = false
    · have below : k < required.below.size := by
        apply Nat.lt_of_not_ge
        intro ge
        simp [required.passes_of_peak ge,closed] at pass
      simp only [closed,Bool.false_eq_true,ite_false]
      exact ⟨k,low,by omega,Nat.le_refl _,by simp [cost,pass]⟩
    rw [ite_eq_left (by simp_all only [Bool.not_eq_false])]
    by_cases small : k ≤ top
    · exact ⟨k,low,by omega,Nat.le_refl _,by simp [cost,pass]⟩
    refine ⟨max n top,by omega,by omega,by omega,?_⟩
    have good : required.passes (max n top) := by
      rwa [required.passes_of_peak (show required.below.size ≤ max n top by omega),
        ← required.passes_of_peak (show required.below.size ≤ k by omega)]
    simp only [cost,good,ite_true]
    exact congrArg some (stable checks (by omega) (by omega))

/-- Failure rules out every size that meets the recording. Otherwise the
result lists exactly the failures at the optimal permitted capacity. -/
theorem bestRepairKeeping_spec :
    match bestRepairKeeping checks required recorded with
    | none => ∀ k, recorded.accepts k → ¬ required.passes k
    | some (n,ids) => recorded.accepts n ∧ required.passes n ∧ ids = failedAt checks n ∧
      ∀ k, recorded.accepts k → required.passes k →
        ids.length ≤ (failedAt checks k).length ∧
        (ids.length = (failedAt checks k).length → n ≤ k) := by
  unfold bestRepairKeeping
  have spec := NatRange.minCost_spec (cost checks required) (first recorded) (span checks required recorded)
  cases hit : NatRange.minCost? (cost checks required) (first recorded) (span checks required recorded)
    <;> rw [hit] at spec
  · intro k ok pass
    obtain ⟨m,lo,hi,_,found⟩ := represent checks required recorded k ok pass
    rw [spec m lo hi] at found
    contradiction
  · rename_i n
    obtain ⟨lo,hi,c,found,best⟩ := spec
    have accepted : recorded.accepts n := by
      cases recorded <;> simp [first,span,CapacityMatch.accepts] at * <;> omega
    unfold cost at found
    split at found
    · rename_i pass
      cases found
      refine ⟨accepted,pass,rfl,?_⟩
      intro k ok good
      obtain ⟨m,low,high,le,eq⟩ := represent checks required recorded k ok good
      obtain ⟨small,tie⟩ := best m low high _ eq
      rw [failedAt_length,failedAt_length]
      exact ⟨small,fun e => Nat.le_trans (tie e) le⟩
    · contradiction

private def unrestricted : Limits := ⟨#[],true⟩

private theorem available : (bestRepairKeeping checks unrestricted recorded).isSome := by
  have spec := bestRepairKeeping_spec checks unrestricted recorded
  cases h : bestRepairKeeping checks unrestricted recorded with
  | some => rfl
  | none =>
    rw [h] at spec
    cases recorded with
    | exact n | atLeast n =>
      exact (spec n (by simp [CapacityMatch.accepts]) (by simp [unrestricted,passes])).elim

/-- Return the capacity and every check to set aside at that size.
Minimize the number of checks first, then the capacity. Honor the recording
even if every scene fails. The default admits any nonnegative capacity. -/
def bestRepair (checks : List Limits) (recorded : CapacityMatch := .atLeast 0) : Nat × List Nat :=
  (bestRepairKeeping checks unrestricted recorded).get (available checks recorded)

/-- The chosen capacity satisfies the recording. The returned indices are
exactly the failures there. No other accepted capacity has fewer failures
or ties the count at a smaller size. -/
theorem bestRepair_spec :
    let result := bestRepair checks recorded
    recorded.accepts result.1 ∧ result.2 = failedAt checks result.1 ∧
    ∀ k, recorded.accepts k →
      result.2.length ≤ (failedAt checks k).length ∧
      (result.2.length = (failedAt checks k).length → result.1 ≤ k) := by
  have spec := bestRepairKeeping_spec checks unrestricted recorded
  have h : bestRepairKeeping checks unrestricted recorded = some (bestRepair checks recorded) :=
    (Option.some_get (available checks recorded)).symm
  rw [h] at spec
  exact ⟨spec.1,spec.2.2.1,fun k ok => spec.2.2.2 k ok (by simp [unrestricted,passes])⟩

/-- A revision list covers the failures exactly when every check outside it
passes. Out-of-range positions and repeated positions give no extra coverage. -/
theorem failedAt_subset_iff (k : Nat) (revisions : List Nat) :
    failedAt checks k ⊆ revisions ↔
      ∀ i c, checks[i]? = some c → i ∉ revisions → c.passes k := by
  constructor
  · intro sub i c hit keep
    apply Classical.byContradiction
    intro fails
    exact keep (sub ((mem_failedAt checks k i).mpr ⟨c,hit,fails⟩))
  · intro passes i mem
    obtain ⟨c,hit,fails⟩ := (mem_failedAt checks k i).mp mem
    apply Classical.byContradiction
    intro keep
    exact fails (passes i c hit keep)

/-- Any accepted capacity and any list of revisions that covers its failures
must revise at least as many positions. In a tie the selected capacity is least. -/
theorem bestRepair_minimal (k : Nat) (revisions : List Nat) (accepted : recorded.accepts k)
    (kept : ∀ i c, checks[i]? = some c → i ∉ revisions → c.passes k) :
    let result := bestRepair checks recorded
    result.2.length ≤ revisions.length ∧ (result.2.length = revisions.length → result.1 ≤ k) := by
  have nodup := List.nodup_range.sublist (failedAt_sublist checks k)
  have bound := nodup.length_le_of_subset ((failedAt_subset_iff checks k revisions).mpr kept)
  obtain ⟨le,tie⟩ := (bestRepair_spec checks recorded).2.2 k accepted
  exact ⟨Nat.le_trans le bound,fun eq => tie (Nat.le_antisymm le (eq ▸ bound))⟩

/-- With no revisions the chosen capacity is the least feasible one. -/
theorem feasible?_eq_bestRepair :
    feasible? checks recorded =
      if (bestRepair checks recorded).2.isEmpty then some (bestRepair checks recorded).1 else none := by
  obtain ⟨accepted,failed,optimal⟩ := bestRepair_spec checks recorded
  have success (k : Nat) : failedAt checks k = [] ↔ ∀ c ∈ checks, c.passes k := by
    rw [← List.subset_nil,failedAt_subset_iff]
    simp [List.getElem?_eq_some_iff,List.mem_iff_getElem]
    exact ⟨fun h _ i hi eq => eq ▸ h i hi, fun h i hi => h _ i hi rfl⟩
  have spec := feasible_spec checks recorded
  cases h : feasible? checks recorded <;> rw [h] at spec
  · have bad : failedAt checks (bestRepair checks recorded).1 ≠ [] :=
      fun e => spec ⟨_,accepted,(success _).mp e⟩
    simp [failed,List.isEmpty_iff,bad]
  · rename_i n
    have clean := (success n).mpr spec.2.1
    have best := optimal n spec.1
    rw [clean,List.length_nil] at best
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero best.1)
    have least := spec.2.2 _ accepted ((success _).mp (failed.symm.trans empty))
    simp [empty,Nat.le_antisymm least (best.2 (by simp [empty]))]

end Gamelib.VoicePool.Limits
