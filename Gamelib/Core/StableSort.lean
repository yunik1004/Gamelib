/-! Filter records before or after a stable sort while preserving the order of ties. -/

namespace Gamelib

variable {A : Type} {le : A → A → Bool}

private theorem insertion (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, (le a b || le b a) = true) (x : A) (xs : List A) :
    ∃ l r, (x :: xs).mergeSort le = l ++ x :: r ∧ xs.mergeSort le = l ++ r ∧
      (∀ y ∈ l, ¬ le x y) ∧ (∀ y ∈ r, le x y) := by
  obtain ⟨l,r,h,tail,lt⟩ := List.mergeSort_cons trans total x xs
  have ord := List.pairwise_mergeSort trans total (x :: xs)
  rw [h] at ord
  exact ⟨l,r,h,tail,by simpa using lt,
    (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1⟩

/-- Filtering commutes with stable sorting for every transitive, total comparator. -/
theorem filter_mergeSort (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, (le a b || le b a) = true) (keep : A → Bool) (xs : List A) :
    (xs.mergeSort le).filter keep = (xs.filter keep).mergeSort le := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l,r,h,tail,lt,ge⟩ := insertion trans total x xs
    rw [tail,List.filter_append] at ih
    rw [h,List.filter_append,List.filter_cons,List.filter_cons]
    split
    · obtain ⟨u,v,g,rest,before,after⟩ := insertion trans total x (xs.filter keep)
      rw [g]
      rw [rest] at ih
      rcases List.append_eq_append_iff.mp ih with ⟨a,ha,hb⟩ | ⟨a,ha,hb⟩
      · cases a with
        | nil => simp [ha,hb]
        | cons y ys =>
          have high := ge y (List.mem_filter.mp (show y ∈ r.filter keep by simp [hb])).1
          exact (before y (by simp [ha]) high).elim
      · cases a with
        | nil => simp [ha,hb]
        | cons y ys =>
          have low := lt y (List.mem_filter.mp (show y ∈ l.filter keep by simp [ha])).1
          exact (low (after y (by simp [hb]))).elim
    · exact ih

end Gamelib
