import Gamelib.Time.Schedule.Debounce
import Gamelib.Time.Spacetime.Order

/-! Specify which timelines already satisfy a per-key cooldown. -/

namespace Gamelib.Timeline

variable {E K : Type} [DecidableEq K] (key : E → K) (gap : Nat)

private def blocked (seen : List (K × Nat)) (e : Timed Nat E) :=
  seen.any fun (other,t) => other == key e.event && e.atTime < t + gap

private def remember (key : E → K) (seen : List (K × Nat)) (e : Timed Nat E) :=
  (key e.event,e.atTime) :: seen.filter (·.1 != key e.event)

private def accepted (seen : List (K × Nat)) : Timeline Nat E → Timeline Nat E
  | [] => []
  | e :: es =>
    if blocked key gap seen e then accepted seen es
    else e :: accepted (remember key seen e) es

private theorem debounce_eq (xs : Timeline Nat E) :
    debounce key gap xs = accepted key gap [] (xs.mergeSort Timed.noLater) := by
  let step := fun (acc : List (K × Nat) × Timeline Nat E) (e : Timed Nat E) =>
    if blocked key gap acc.1 e then acc else (remember key acc.1 e,e :: acc.2)
  have aux (ys : Timeline Nat E) (seen : List (K × Nat)) (out : Timeline Nat E) :
      (ys.foldl step (seen,out)).2.reverse = out.reverse ++ accepted key gap seen ys := by
    induction ys generalizing seen out with
    | nil => simp [accepted]
    | cons e es ih =>
      cases h : blocked key gap seen e <;> simp [List.foldl_cons,step,h,accepted,ih]
  exact aux (xs.mergeSort Timed.noLater) [] []

private theorem free_iff (seen : List (K × Nat)) (e : Timed Nat E) :
    blocked key gap seen e = false ↔
      ∀ row ∈ seen, row.1 = key e.event → row.2 + gap ≤ e.atTime := by
  simp [blocked,List.any_eq_false]

private theorem accepted_spec (seen : List (K × Nat)) (xs : Timeline Nat E) :
    let ys := accepted key gap seen xs
    ys.Sublist xs ∧
    ys.Pairwise (fun a b => key a.event = key b.event → a.atTime + gap ≤ b.atTime) ∧
    ∀ e ∈ ys, blocked key gap seen e = false := by
  induction xs generalizing seen with
  | nil => simp [accepted]
  | cons x xs ih =>
    cases h : blocked key gap seen x with
    | true =>
      simp only [accepted,h,ite_true]
      exact ⟨(ih seen).1.cons x,(ih seen).2⟩
    | false =>
      simp only [accepted,h,Bool.false_eq_true,ite_false,List.pairwise_cons,List.forall_mem_cons]
      obtain ⟨sub,pair,free⟩ := ih (remember key seen x)
      refine ⟨sub.cons_cons x,⟨?_,pair⟩,trivial,?_⟩
      · intro e he
        exact (free_iff key gap _ _).mp (free e he) _ List.mem_cons_self
      · intro e he
        rw [free_iff]
        intro row mem same
        have bound := (free_iff key gap _ _).mp (free e he)
        by_cases eq : row.1 = key x.event
        · have old := (free_iff key gap _ _).mp h row mem eq
          have new := bound _ List.mem_cons_self (eq.symm.trans same)
          exact Nat.le_trans old (Nat.le_trans (Nat.le_add_right _ _) new)
        · exact bound row (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem,by simpa using eq⟩)) same

/-- Filtering never rearranges the stable chronological sort. -/
theorem debounce_sublist (xs : Timeline Nat E) :
    (debounce key gap xs).Sublist (xs.mergeSort Timed.noLater) := by
  rw [debounce_eq]
  exact (accepted_spec key gap _ _).1

theorem debounce_ordered (xs : Timeline Nat E) :
    (debounce key gap xs).Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  (Timed.sort_ordered xs).sublist (debounce_sublist key gap xs)

/-- Every pair of retained events sharing a key is at least `gap` ticks apart. -/
theorem debounce_spaced (xs : Timeline Nat E) :
    (debounce key gap xs).Pairwise
      (fun a b => key a.event = key b.event → a.atTime + gap ≤ b.atTime) := by
  rw [debounce_eq]
  exact (accepted_spec key gap _ _).2.1

private theorem accepted_all (xs : Timeline Nat E) (seen : List (K × Nat))
    (spaced : xs.Pairwise (fun a b => key a.event = key b.event → a.atTime + gap ≤ b.atTime))
    (free : ∀ e ∈ xs, blocked key gap seen e = false) :
    accepted key gap seen xs = xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,tail⟩ := List.pairwise_cons.mp spaced
    simp only [accepted,free x List.mem_cons_self,Bool.false_eq_true,ite_false,List.cons.injEq,
      true_and]
    apply ih _ tail
    intro e he
    rw [free_iff]
    intro row mem same
    rcases List.mem_cons.mp mem with rfl | prev
    · exact hx e he same
    · exact (free_iff key gap _ _).mp (free e (List.mem_cons_of_mem x he)) row
        (List.mem_filter.mp prev).1 same

/-- A timeline survives unchanged exactly when its timestamps are ordered
and every pair with a common key respects the cooldown. -/
theorem debounce_eq_self_iff (xs : Timeline Nat E) :
    debounce key gap xs = xs ↔
      xs.Pairwise (fun a b => a.atTime ≤ b.atTime) ∧
      xs.Pairwise (fun a b => key a.event = key b.event → a.atTime + gap ≤ b.atTime) := by
  constructor
  · intro eq
    rw [← eq]
    exact ⟨debounce_ordered key gap xs,debounce_spaced key gap xs⟩
  · rintro ⟨ordered,spaced⟩
    have sorted : xs.mergeSort Timed.noLater = xs :=
      List.mergeSort_of_pairwise (by simpa [Timed.noLater] using ordered)
    rw [debounce_eq,sorted]
    exact accepted_all key gap xs [] spaced (by simp [blocked])

@[simp] theorem debounce_idem (xs : Timeline Nat E) :
    debounce key gap (debounce key gap xs) = debounce key gap xs :=
  (debounce_eq_self_iff key gap _).mpr ⟨debounce_ordered key gap xs,debounce_spaced key gap xs⟩

/-- Zero cooldown sorts events without dropping any, even at equal ticks. -/
theorem debounce_zero (xs : Timeline Nat E) :
    debounce key 0 xs = xs.mergeSort Timed.noLater := by
  rw [debounce_eq]
  apply accepted_all
  · apply List.Pairwise.imp _ (Timed.sort_ordered xs)
    intro a b le _
    exact le
  · simp [blocked]

end Gamelib.Timeline
