import Gamelib.Core.Foundation
namespace Gamelib

structure Timed (Time Event : Type) where
  atTime : Time
  event : Event
  deriving Repr, DecidableEq

abbrev Timeline (Time Event : Type) := List (Timed Time Event)
abbrev Region (Point : Type) := Point → Prop

structure Transform (Local World : Type) where
  apply : Local → World

def Region.preimage {A B : Type} (r : Region B) (f : Transform A B) : Region A :=
  fun x => r (f.apply x)

namespace Timed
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

def noLater (x y : Timed Nat E) := decide (x.atTime ≤ y.atTime)

theorem sort_ordered (xs : Timeline Nat E) :
    (xs.mergeSort noLater).Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  (List.pairwise_mergeSort (le := noLater (E := E))
    (by simp [noLater]; intros; omega) (by simp [noLater]; intros; omega) xs).imp
      (by simp [noLater])

private theorem insertion (x : Timed Nat E) (xs : Timeline Nat E) :
    ∃ l r, (x :: xs).mergeSort noLater = l ++ x :: r ∧ xs.mergeSort noLater = l ++ r ∧
      (∀ y ∈ l, y.atTime < x.atTime) ∧ (∀ y ∈ r, x.atTime ≤ y.atTime) := by
  obtain ⟨l,r,h,tail,lt⟩ := List.mergeSort_cons (le := noLater (E := E))
    (by simp [noLater]; intros; omega) (by simp [noLater]; intros; omega) x xs
  have ord := sort_ordered (x :: xs)
  rw [h] at ord
  exact ⟨l,r,h,tail,by simpa [noLater] using lt,
    (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1⟩

/-- A stable timestamp sort keeps the relative order of any selected events. -/
theorem filter_sort (xs : Timeline Nat E) :
    (xs.mergeSort noLater).filter keep = (xs.filter keep).mergeSort noLater := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l,r,h,tail,lt,ge⟩ := insertion x xs
    rw [tail,List.filter_append] at ih
    rw [h,List.filter_append,List.filter_cons,List.filter_cons]
    split
    · obtain ⟨u,v,g,rest,before,after⟩ := insertion x (xs.filter keep)
      rw [g]
      rw [rest] at ih
      rcases List.append_eq_append_iff.mp ih with ⟨a,ha,hb⟩ | ⟨a,ha,hb⟩
      · cases a with
        | nil => simp [ha,hb]
        | cons y ys =>
          have le := ge y (List.mem_filter.mp (show y ∈ r.filter keep by simp [hb])).1
          exact (Nat.not_lt_of_ge le (before y (by simp [ha]))).elim
      · cases a with
        | nil => simp [ha,hb]
        | cons y ys =>
          have low := lt y (List.mem_filter.mp (show y ∈ l.filter keep by simp [ha])).1
          exact (Nat.not_lt_of_ge (after y (by simp [hb])) low).elim
    · exact ih

theorem sort_split (t : Nat) (xs : Timeline Nat E) :
    xs.mergeSort noLater =
      (xs.filter fun p => p.atTime ≤ t).mergeSort noLater ++
      (xs.filter fun p => t < p.atTime).mergeSort noLater := by
  rw [← filter_sort,← filter_sort]
  generalize h : xs.mergeSort noLater = ys
  have sorted := sort_ordered xs
  rw [h] at sorted
  clear h
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    obtain ⟨bound,rest⟩ := List.pairwise_cons.mp sorted
    by_cases le : x.atTime ≤ t
    · simp [le,Nat.not_lt_of_ge le,← ih rest]
    · have late : ∀ y ∈ ys, t < y.atTime :=
        fun y m => Nat.lt_of_lt_of_le (Nat.lt_of_not_ge le) (bound y m)
      have empty : (ys.filter fun p => p.atTime ≤ t) = [] :=
        List.filter_eq_nil_iff.mpr fun y m => by simp [Nat.not_le_of_gt (late y m)]
      have all : (ys.filter fun p => t < p.atTime) = ys :=
        List.filter_eq_self.mpr fun y m => decide_eq_true (late y m)
      simp [le,Nat.lt_of_not_ge le,empty,all]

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

end Timed
end Gamelib
