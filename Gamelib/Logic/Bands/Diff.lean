import Gamelib.Logic.Bands.Table

/-! Compare selected outputs on maximal ranges, including unbounded tails. -/

namespace Gamelib.Band
variable {O : Type} (rows : List (Band O))

section Differences

section Spans
variable {A : Type} (value : Nat → Option A)

private def emit (first : Nat) (stop : Option Nat) : List (Band A) :=
  (value first).toList.map fun x => ⟨toString first,first,stop,x⟩

private def spans (first : Nat) : List Nat → List (Band A)
  | [] => emit value first none
  | n::ns =>
    if first < n then emit value first (some n) ++ spans n ns else spans first ns

private theorem constant_until (lo hi : Nat) (le : lo ≤ hi)
    (stable : ∀ n, lo < n → n ≤ hi → value (n-1) = value n) : value lo = value hi := by
  induction hi with
  | zero => rw [show lo = 0 by omega]
  | succ hi ih =>
    by_cases h : lo = hi+1
    · rw [h]
    exact (ih (by omega) (fun n a b => stable n a (by omega))).trans
      (stable (hi+1) (by omega) (Nat.le_refl _))

private theorem spans_spec (cuts : List Nat) (sorted : cuts.Pairwise (· ≤ ·))
    (lo : Nat) (cover : ∀ n, lo < n → value (n-1) ≠ value n → n ∈ cuts) (x : Nat) :
    ((spans value lo cuts).filter (·.accepts x)).map Band.output =
      if lo ≤ x then (value x).toList else [] := by
  induction cuts generalizing lo with
  | nil =>
    have eq (le : lo ≤ x) := constant_until value lo x le (fun n a _ =>
      Classical.byContradiction fun ne => List.not_mem_nil (cover n a ne))
    by_cases le : lo ≤ x
    · cases hx : value x <;> simp [hx,spans,emit,eq le,accepts,le]
    · simp [spans,emit,accepts,le]
  | cons n ns ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have rest (k) (le : n ≤ k) (a : lo ≤ k) :
        ∀ i, k < i → value (i-1) ≠ value i → i ∈ ns := by
      intro i lt ne
      exact (List.mem_cons.mp (cover i (by omega) ne)).resolve_left (by omega)
    rw [spans]
    split
    · rename_i lt
      rw [List.filter_append,List.map_append,ih tail n (rest n (Nat.le_refl _) (by omega))]
      by_cases later : n ≤ x
      · simp [emit,accepts,later,Nat.le_trans (Nat.le_of_lt lt) later]
      by_cases early : lo ≤ x
      · have eq := constant_until value lo x early fun i a b => by
          apply Classical.byContradiction
          intro ne
          rcases List.mem_cons.mp (cover i a ne) with rfl | m
          · omega
          have := head i m
          omega
        cases hx : value x <;> simp [hx,emit,accepts,early,later,eq]
      · simp [emit,accepts,early,later]
    · exact ih tail lo (rest lo (by omega) (Nat.le_refl _))

private theorem spans_endpoints (cuts : List Nat) (lo : Nat)
    (start : lo = 0 ∨ value (lo-1) ≠ value lo)
    (changes : ∀ n ∈ cuts, value (n-1) ≠ value n)
    (r : Band A) (mem : r ∈ spans value lo cuts) :
    r.accepts r.first ∧ (r.first = 0 ∨ value (r.first-1) ≠ value r.first) ∧
      ∀ n ∈ r.stop, value (n-1) ≠ value n := by
  induction cuts generalizing lo with
  | nil =>
    simp only [spans,emit,List.mem_map] at mem
    obtain ⟨x,_,rfl⟩ := mem
    exact ⟨by simp [accepts],start,by simp⟩
  | cons n rest ih =>
    obtain ⟨h,tail⟩ := List.forall_mem_cons.mp changes
    rw [spans] at mem
    split at mem
    · rename_i lt
      rcases List.mem_append.mp mem with m | m
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
        exact ⟨by simp [accepts,lt],start,by simpa using h⟩
      exact ih n (.inr h) tail m
    · exact ih lo start tail mem

end Spans

variable [DecidableEq O] (after : List (Band O))

/-- Compare the first matching outputs. A missing match differs from any output. -/
def differenceAt (n : Nat) : Option (Option O × Option O) :=
  let old := (table rows).run n
  let new := (table after).run n
  if old = new then none else some (old,new)

private def cuts :=
  ((boundaries rows ++ boundaries after).eraseDups.filter fun n =>
    differenceAt rows after (n-1) ≠ differenceAt rows after n).mergeSort (· ≤ ·)

/-- Maximal ranges where the selected outputs differ, including unbounded tails. -/
def diff : List (Band (Option O × Option O)) :=
  spans (differenceAt rows after) 0 (cuts rows after)

theorem diff_spec (n : Nat) :
    ((diff rows after).filter (·.accepts n)).map Band.output =
      (differenceAt rows after n).toList := by
  have order : (cuts rows after).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)
  have cover (i : Nat) (pos : 0 < i) (ne : differenceAt rows after (i-1) ≠ differenceAt rows after i) :
      i ∈ cuts rows after := by
    simp only [cuts,List.mem_mergeSort,List.mem_filter,List.mem_eraseDups,List.mem_append,
      decide_eq_true_eq]
    refine ⟨?_,ne⟩
    apply Classical.byContradiction
    intro miss
    have stable (rs : List (Band O)) (absent : i ∉ boundaries rs) :
        (table rs).run (i-1) = (table rs).run i := by
      apply run_stable
      intro k mem
      have : k ≠ i := fun e => absent (e ▸ mem)
      omega
    exact ne (by simp [differenceAt,stable rows (fun m => miss (.inl m)),
      stable after (fun m => miss (.inr m))])
  exact (spans_spec _ _ order 0 cover n).trans (ite_eq_left (Nat.zero_le n))

/-- No returned range is empty. Each finite edge marks a change in the
before/after pair, including transitions to and from agreement. -/
theorem diff_endpoints (r : Band (Option O × Option O)) (mem : r ∈ diff rows after) :
    let value := differenceAt rows after
    r.accepts r.first ∧ (r.first = 0 ∨ value (r.first-1) ≠ value r.first) ∧
      ∀ n ∈ r.stop, value (n-1) ≠ value n := by
  apply spans_endpoints _ _ 0 (.inl rfl) _ r mem
  intro n hn
  simp only [cuts,List.mem_mergeSort,List.mem_filter,decide_eq_true_eq] at hn
  exact hn.2

theorem diff_empty :
    diff rows after = [] ↔ ∀ n, (table rows).run n = (table after).run n := by
  constructor
  · intro empty n
    have h := diff_spec rows after n
    by_cases eq : (table rows).run n = (table after).run n
    · exact eq
    simp [empty,differenceAt,eq] at h
  · intro same
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r mem
    have present := (diff_endpoints rows after r mem).1
    have h := diff_spec rows after r.first
    have m : r.output ∈ (differenceAt rows after r.first).toList :=
      h ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,present⟩)
    simp [differenceAt,same] at m

end Differences

end Gamelib.Band
