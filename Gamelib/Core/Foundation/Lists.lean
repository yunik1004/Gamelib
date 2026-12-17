/-! Duplicate removal and sums over subsets of lists. -/

namespace Gamelib

theorem eraseDups_nodup_of_lawful {K : Type} [BEq K] [LawfulBEq K] (keys : List K) : keys.eraseDups.Nodup := by
  suffices ∀ seen : List K, seen.Nodup →
      (List.eraseDupsBy.loop (· == ·) keys seen).Nodup from this [] (by simp)
  induction keys with
  | nil => intro seen nd; exact List.pairwise_reverse.mpr (nd.imp fun h => Ne.symm h)
  | cons k ks ih =>
    intro seen unique
    rw [List.eraseDupsBy.loop]
    cases h : seen.any (k == ·)
    · apply ih
      simp at h
      exact List.nodup_cons.mpr ⟨fun mem => h k mem rfl,unique⟩
    · exact ih seen unique

theorem eraseDups_nodup {K : Type} [DecidableEq K] (keys : List K) : keys.eraseDups.Nodup :=
  eraseDups_nodup_of_lawful keys

theorem filter_eraseDups {A : Type} [BEq A] [LawfulBEq A]
    (keep : A → Bool) (xs : List A) :
    xs.eraseDups.filter keep = (xs.filter keep).eraseDups := by
  suffices ∀ seen : List A, (List.eraseDupsBy.loop (· == ·) xs seen).filter keep =
      List.eraseDupsBy.loop (· == ·) (xs.filter keep) (seen.filter keep) from this []
  induction xs with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    intro seen
    rw [List.eraseDupsBy.loop]
    cases hx : keep x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hx])]
      split <;> simp [ih,hx]
    | true =>
      have same : (seen.filter keep).any (x == ·) = seen.any (x == ·) := by
        apply Bool.eq_iff_iff.mpr
        simp [hx]
      rw [List.filter_cons_of_pos hx,List.eraseDupsBy.loop,same]
      split <;> simp [ih,hx]

theorem sum_le_of_nodup_subset {K : Type} [DecidableEq K] (price : K → Nat) {xs ys : List K} (nd : xs.Nodup)
    (sub : xs ⊆ ys) : (xs.map price).sum ≤ (ys.map price).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons k xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have perm := List.perm_cons_erase (sub (List.mem_cons_self ..))
    rw [(perm.map price).sum_nat,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    apply Nat.add_le_add_left
    apply ih rest
    intro key mem
    have ne : key ≠ k := by rintro rfl; contradiction
    exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ mem))

end Gamelib
