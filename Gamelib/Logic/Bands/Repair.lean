import Gamelib.Logic.Bands.Indexed

/-! Find all single-row deletions that restore a common setting for every key. -/

namespace Gamelib.Band

variable {K O : Type} (limits : List (K × Band O))

variable [DecidableEq K] [Hashable K]

-- The first occurrence of the same endpoints suffices. If an identical row
-- survives a deletion it still imposes the same constraint, whatever its label.
private def position (k : K) (r : Band O) :=
  limits.findIdx fun (j,s) => j == k && s.first == r.first && s.stop == r.stop

private def orderedPair (i j : Nat) :=
  if i == j then [i] else [min i j, max i j]

private theorem mem_orderedPair (i j n : Nat) : n ∈ orderedPair i j ↔ n = i ∨ n = j := by
  unfold orderedPair
  split <;> simp_all <;> omega

/-- Return all zero-based indices whose individual deletion restores feasibility,
in ascending order. Return the empty list if no change is needed or if one deletion
cannot suffice. Check at most two candidates against the complete list. -/
def singleRemovals : List Nat :=
  match firstConflict? limits with
  | none => []
  | some (_,k,a,b) =>
    (orderedPair (position limits k a) (position limits k b)).filter fun i =>
      (firstConflict? (limits.eraseIdx i)).isNone

private theorem survives {α : Type} {xs : List α} {i j : Nat} (h : j < xs.length)
    (ne : i ≠ j) : xs[j] ∈ xs.eraseIdx i := by
  apply List.mem_of_getElem? (i := if j < i then j else j-1)
  split
  · rw [List.getElem?_eraseIdx_of_lt (by omega), List.getElem?_eq_getElem h]
  · rw [List.getElem?_eraseIdx_of_ge (by omega), show j-1+1 = j by omega, List.getElem?_eq_getElem h]

omit [Hashable K] in
private theorem retained {i : Nat} {k : K} {r : Band O}
    (mem : (k,r) ∈ limits) (ne : i ≠ position limits k r)
    {values : K → Nat} (ok : ∀ j s, (j,s) ∈ limits.eraseIdx i → s.accepts (values j)) :
    r.accepts (values k) := by
  let p := fun (x : K × Band O) => x.1 == k && x.2.first == r.first && x.2.stop == r.stop
  have lt : limits.findIdx p < limits.length :=
    List.findIdx_lt_length_of_exists ⟨(k,r),mem,by simp [p]⟩
  have prop : p limits[limits.findIdx p] := List.findIdx_getElem
  have hit := survives lt ne
  generalize limits[limits.findIdx p] = x at prop hit
  obtain ⟨j,s⟩ := x
  simp [p] at prop
  obtain ⟨⟨rfl,lo⟩,hi⟩ := prop
  simpa [accepts,lo,hi] using ok j s hit

/-- A listed deletion succeeds and every successful single deletion is listed.
A feasible input needs no repair. -/
theorem mem_singleRemovals_iff (i : Nat) :
    i ∈ singleRemovals limits ↔ ¬Feasible limits ∧ Feasible (limits.eraseIdx i) := by
  unfold singleRemovals
  cases h : firstConflict? limits with
  | none => simp [(firstConflict?_eq_none_iff limits).mp h]
  | some result =>
    obtain ⟨n,k,a,b⟩ := result
    have bad : ¬Feasible limits := by rw [← firstConflict?_eq_none_iff,h]; simp
    simp only [List.mem_filter, mem_orderedPair, Option.isNone_iff_eq_none,
      firstConflict?_eq_none_iff, bad, not_false_eq_true, true_and]
    refine and_iff_right_of_imp ?_
    rintro ⟨values,ok⟩
    have report := firstConflict?_spec limits
    rw [h] at report
    have pair := conflict_spec (atKey (limits.take (n+1)) k)
    rw [report.2.2.1] at pair
    obtain ⟨ma,mb,disjoint⟩ := pair
    by_cases ha : i = position limits k a
    · exact Or.inl ha
    right
    apply Classical.byContradiction
    intro hb
    exact disjoint (values k)
      ⟨retained limits (List.mem_of_mem_take ((mem_atKey ..).mp ma)) ha ok,
       retained limits (List.mem_of_mem_take ((mem_atKey ..).mp mb)) hb ok⟩

/-- Candidate positions are strictly increasing, with no repeats. -/
theorem singleRemovals_sorted : (singleRemovals limits).Pairwise (· < ·) := by
  unfold singleRemovals
  split
  · exact .nil
  apply List.Pairwise.filter
  unfold orderedPair
  split <;> simp_all <;> omega

/-- Every successful deletion must remove one of two incompatible restrictions. -/
theorem singleRemovals_length_le : (singleRemovals limits).length ≤ 2 := by
  unfold singleRemovals
  split
  · simp
  apply Nat.le_trans (List.length_filter_le ..)
  unfold orderedPair
  split <;> simp

/-- A successful deletion always names an existing row. -/
theorem singleRemovals_lt {i : Nat} (hit : i ∈ singleRemovals limits) :
    i < limits.length := by
  obtain ⟨bad,good⟩ := (mem_singleRemovals_iff limits i).mp hit
  exact Nat.lt_of_not_ge fun h => bad ((List.eraseIdx_eq_self.mpr h) ▸ good)

end Gamelib.Band
