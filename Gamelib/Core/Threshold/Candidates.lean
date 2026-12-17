import Gamelib.Core.Threshold.Basic

namespace Gamelib.Threshold

variable (test : Nat → Bool) (P : Nat → Prop)

/-- Binary search a finite set of candidates for the greatest passing value.
The test must be downward closed on the candidates. The list may be unsorted and contain duplicates. -/
def greatestAmong? (xs : List Nat) : Option Nat :=
  let ys := xs.mergeSort (· ≤ ·)
  (greatest? (fun i => ys[i]?.any test) (ys.length-1)).bind fun i => ys[i]?

theorem greatestAmong_spec (check : ∀ n, test n ↔ P n)
    (xs : List Nat) (down : ∀ {a b}, a ∈ xs → b ∈ xs → P b → a ≤ b → P a) :
    match greatestAmong? test xs with
    | none => ∀ n ∈ xs, ¬ P n
    | some n => n ∈ xs ∧ P n ∧ ∀ k ∈ xs, P k → k ≤ n := by
  let ys := xs.mergeSort (· ≤ ·)
  have order : ys.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) xs).imp (by simp)
  have le {i j : Nat} (hi : i < ys.length) (hj : j < ys.length) (h : i ≤ j) : ys[i] ≤ ys[j] := by
    rcases Nat.eq_or_lt_of_le h with rfl | lt
    · exact Nat.le_refl _
    exact List.pairwise_iff_getElem.mp order _ _ hi hj lt
  let ok := fun i => ∃ h : i < ys.length, P ys[i]
  have valid (i : Nat) : ys[i]?.any test ↔ ok i := by
    by_cases hi : i < ys.length
    · simp [ok,hi,check]
    simp [ok,hi]
  have mem (x) : x ∈ ys ↔ x ∈ xs := by simp [ys]
  have mono {i j : Nat} (pass : ok j) (ij : i ≤ j) : ok i := by
    obtain ⟨hj,h⟩ := pass
    have hi : i < ys.length := by omega
    exact ⟨hi,down ((mem _).mp (List.getElem_mem hi))
      ((mem _).mp (List.getElem_mem hj)) h (le hi hj ij)⟩
  have spec := greatest_spec _ ok valid mono (ys.length-1)
  unfold greatestAmong?
  dsimp only
  cases hit : greatest? (fun i => ys[i]?.any test) (ys.length-1) with
  | none =>
    rw [hit] at spec
    intro x hx pass
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((mem x).mpr hx)
    exact spec i (by omega) ⟨hi,pass⟩
  | some i =>
    rw [hit] at spec
    obtain ⟨⟨hi,pass⟩,_,last⟩ := spec
    simp only [Option.bind_some]
    unfold ys at hi
    rw [List.getElem?_eq_getElem hi]
    refine ⟨(mem _).mp (List.getElem_mem _),pass,?_⟩
    intro x hx px
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((mem x).mpr hx)
    exact le hj hi (last j (by omega) ⟨hj,px⟩)

end Gamelib.Threshold
