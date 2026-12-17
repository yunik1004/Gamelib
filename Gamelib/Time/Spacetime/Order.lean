import Gamelib.Time.Order
import Gamelib.Time.Spacetime.Basic

namespace Gamelib.Timed
variable {E : Type} (keep : Timed Nat E → Bool)

private theorem filter_front {x : Timed Nat E} {xs ys : Timeline Nat E}
    (first : ∀ y ∈ ys, x.atTime ≤ y.atTime) :
    (x :: xs).merge (ys.filter keep) (fun a b => a.atTime ≤ b.atTime) =
      x :: xs.merge (ys.filter keep) (fun a b => a.atTime ≤ b.atTime) := by
  cases h : ys.filter keep with
  | nil => simp
  | cons y tail =>
    have m : y ∈ ys.filter keep := by simp [h]
    exact List.cons_merge_cons_pos _ _ _ (decide_eq_true (first y (List.mem_filter.mp m).1))

private theorem filter_back {y : Timed Nat E} {xs ys : Timeline Nat E}
    (first : ∀ x ∈ xs, y.atTime < x.atTime) :
    (xs.filter keep).merge (y :: ys) (fun a b => a.atTime ≤ b.atTime) =
      y :: (xs.filter keep).merge ys (fun a b => a.atTime ≤ b.atTime) := by
  cases h : xs.filter keep with
  | nil => simp
  | cons x tail =>
    have m : x ∈ xs.filter keep := by simp [h]
    exact List.cons_merge_cons_neg _ _ _ (by
      simp [Nat.not_le_of_gt (first x (List.mem_filter.mp m).1)])

/-- Filtering a chronological merge preserves the tie order of retained events. -/
theorem filter_merge {xs ys : Timeline Nat E}
    (left : xs.Pairwise fun a b => a.atTime ≤ b.atTime)
    (right : ys.Pairwise fun a b => a.atTime ≤ b.atTime) :
    (xs.merge ys (fun a b => a.atTime ≤ b.atTime)).filter keep =
      (xs.filter keep).merge (ys.filter keep) (fun a b => a.atTime ≤ b.atTime) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,sx⟩ := List.pairwise_cons.mp left
    induction ys with
    | nil => simp
    | cons y ys next =>
      obtain ⟨hy,sy⟩ := List.pairwise_cons.mp right
      by_cases le : x.atTime ≤ y.atTime
      · have before : ∀ z ∈ y :: ys, x.atTime ≤ z.atTime :=
          List.forall_mem_cons.mpr ⟨le,fun z m => Nat.le_trans le (hy z m)⟩
        rw [List.cons_merge_cons,ite_eq_left (decide_eq_true le),List.filter_cons,
          ih sx right,List.filter_cons (x := x)]
        split
        · exact (filter_front keep before).symm
        · rfl
      · have before : ∀ z ∈ x :: xs, y.atTime < z.atTime :=
          List.forall_mem_cons.mpr ⟨Nat.lt_of_not_ge le,
            fun z m => Nat.lt_of_lt_of_le (Nat.lt_of_not_ge le) (hx z m)⟩
        rw [List.cons_merge_cons,ite_eq_right (by simp [le]),List.filter_cons,
          next sy,List.filter_cons (x := y)]
        split
        · exact (filter_back keep before).symm
        · rfl

theorem sort_ordered (xs : Timeline Nat E) :
    (xs.mergeSort noLater).Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  TimeOrder.sort_ordered atTime xs

/-- A stable timestamp sort keeps the relative order of any selected events. -/
theorem filter_sort (xs : Timeline Nat E) :
    (xs.mergeSort noLater).filter keep = (xs.filter keep).mergeSort noLater :=
  TimeOrder.filter_sort atTime keep xs

-- Sorted timelines are determined by the sequence of events at each tick.

theorem ordered_ext (xs ys : Timeline Nat E)
    (left : xs.Pairwise fun a b => a.atTime ≤ b.atTime)
    (right : ys.Pairwise fun a b => a.atTime ≤ b.atTime)
    (same : ∀ t, xs.filter (·.atTime == t) = ys.filter (·.atTime == t)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := same y.atTime; simp at this
  | cons x xs ih =>
    cases ys with
    | nil => have := same x.atTime; simp at this
    | cons y ys =>
      obtain ⟨lo,ls⟩ := List.pairwise_cons.mp left
      obtain ⟨hi,rs⟩ := List.pairwise_cons.mp right
      have eq : x = y := by
        have mx : x ∈ (x :: xs).filter (·.atTime == x.atTime) := by simp
        have my : y ∈ (y :: ys).filter (·.atTime == y.atTime) := by simp
        rw [same] at mx
        rw [← same] at my
        simp at mx my
        have atX := same x.atTime
        by_cases h : y.atTime = x.atTime
        · simp [h] at atX
          exact atX.1
        grind
      subst y
      congr 1
      apply ih _ ls rs
      intro t
      specialize same t
      simp only [List.filter_cons] at same
      split at same <;> simpa using same

theorem sort_at_tick (xs : Timeline Nat E) (n : Nat) :
    (xs.mergeSort noLater).filter (·.atTime == n) = xs.filter (·.atTime == n) :=
  TimeOrder.sort_at_tick atTime xs n

/-- Replacing each event with a batch at the same tick commutes with stable sorting. -/
theorem sort_flatMap {F : Type} (f : Timed Nat E → Timeline Nat F)
    (same : ∀ x, ∀ y ∈ f x, y.atTime = x.atTime) (xs : Timeline Nat E) :
    (xs.flatMap f).mergeSort noLater = (xs.mergeSort noLater).flatMap f := by
  apply ordered_ext _ _ (sort_ordered _)
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact List.pairwise_of_forall_mem_list fun x m y h => by rw [same a x m,same a y h]; exact Nat.le_refl _
    exact (sort_ordered xs).imp fun {a b} le x m y h => by rw [same a x m,same b y h]; exact le
  intro n
  have pick (ys : Timeline Nat E) :
      (ys.flatMap f).filter (·.atTime == n) = (ys.filter (·.atTime == n)).flatMap f := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      rw [List.flatMap_cons,List.filter_append,ih,List.filter_cons]
      split
      · rename_i h
        rw [List.filter_eq_self.mpr (fun y m => by rw [same x y m]; exact h)]
        rfl
      · rename_i h
        rw [List.filter_eq_nil_iff.mpr (fun y m => by rw [same x y m]; exact h)]
        rfl
  rw [sort_at_tick,pick,pick,sort_at_tick]

theorem sort_split (t : Nat) (xs : Timeline Nat E) :
    xs.mergeSort noLater =
      (xs.filter fun p => p.atTime ≤ t).mergeSort noLater ++
      (xs.filter fun p => t < p.atTime).mergeSort noLater := by
  rw [← filter_sort,← filter_sort]
  exact TimeOrder.split_through atTime _ t (sort_ordered xs)

/-- Split a chronological merge at tick t. Events at t from the left
list precede any right events at t in the second segment. -/
theorem merge_cut {t : Nat} {xs ys us vs : Timeline Nat E}
    (left : ∀ x ∈ xs, x.atTime ≤ t) (right : ∀ y ∈ ys, y.atTime ≤ t)
    (later : ∀ u ∈ us, t < u.atTime) (after : ∀ v ∈ vs, t ≤ v.atTime) :
    (xs ++ us).merge (ys ++ vs) noLater = xs.merge ys noLater ++ us.merge vs noLater := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp
    | cons y ys ih =>
      obtain ⟨hy,rest⟩ := List.forall_mem_cons.mp right
      cases us with
      | nil => simp
      | cons u us =>
        have no : ¬ noLater u y := by
          have := later u (by simp)
          simp only [noLater,decide_eq_true_eq]
          omega
        simp only [List.nil_append,List.cons_append,List.nil_merge,List.cons_merge_cons_neg _ _ _ no]
        simpa using congrArg (List.cons y) (ih rest)
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.forall_mem_cons.mp left
    induction ys with
    | nil =>
      cases vs with
      | nil => simp
      | cons v vs =>
        have yes : noLater x v := decide_eq_true (Nat.le_trans hx (after v (by simp)))
        simpa [yes] using congrArg (List.cons x) (ih rest right)
    | cons y ys next =>
      rw [List.cons_append,List.cons_append,List.cons_merge_cons,List.cons_merge_cons]
      split
      · exact congrArg (List.cons x) (ih rest right)
      · exact congrArg (List.cons y) (next (List.forall_mem_cons.mp right).2)

end Gamelib.Timed
