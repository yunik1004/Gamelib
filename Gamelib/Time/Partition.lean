import Gamelib.Time.Order
import Gamelib.Time.Schedule.Window

namespace Gamelib.Window

private def divide (w : Window) : List Nat → List Window
  | [] => [w]
  | n :: ns =>
    if h : w.start < n ∧ n < w.stop then
      ⟨w.start,n,h.1⟩ :: divide ⟨n,w.stop,h.2⟩ ns
    else divide w ns

/-- Split a half-open window at the distinct interior cuts, in time order. -/
def partition (w : Window) (cuts : List Nat) :=
  divide w (cuts.mergeSort (· ≤ ·))

private def divideTR (acc : List Window) (w : Window) : List Nat → List Window
  | [] => (w :: acc).reverse
  | n :: ns =>
    if h : w.start < n ∧ n < w.stop then
      divideTR (⟨w.start,n,h.1⟩ :: acc) ⟨n,w.stop,h.2⟩ ns
    else divideTR acc w ns

private theorem divideTR_eq (acc : List Window) (w : Window) (cuts : List Nat) :
    divideTR acc w cuts = acc.reverse ++ divide w cuts := by
  induction cuts generalizing acc w with
  | nil => simp [divideTR,divide]
  | cons n ns ih =>
    rw [divideTR,divide]
    split <;> simp [ih]

private def partitionFast (w : Window) (cuts : List Nat) :=
  divideTR [] w (TimeOrder.sort id cuts)

@[csimp] private theorem partition_fast : partition = partitionFast := by
  funext w cuts
  simp [partition,partitionFast,divideTR_eq,TimeOrder.sort]

private theorem divide_spec (w : Window) (cuts : List Nat) (sorted : cuts.Pairwise (· ≤ ·))
    (t : Nat) :
    (w.active t ↔ ∃ s ∈ divide w cuts, s.active t) ∧
    ∀ s ∈ divide w cuts, ∀ n ∈ cuts, n ≤ s.start ∨ s.stop ≤ n := by
  induction cuts generalizing w t with
  | nil => simp [divide]
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    rw [divide]
    split
    · rename_i h
      obtain ⟨a,b⟩ := ih ⟨x,w.stop,h.2⟩ rest t
      constructor
      · simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,← a]
        simp only [active,Bool.and_eq_true,decide_eq_true_eq]
        omega
      · intro s m n hn
        rcases List.mem_cons.mp m with rfl | m
        · simp only
          rcases List.mem_cons.mp hn with rfl | hn
          · omega
          · exact .inr (first n hn)
        · rcases List.mem_cons.mp hn with rfl | hn
          · have ordered := s.ordered
            have on : s.active s.start := by simp [active,ordered]
            have := (ih ⟨n,w.stop,h.2⟩ rest s.start).1.mpr ⟨s,m,on⟩
            simp [active] at this
            exact .inl this.1
          · exact b s m n hn
    · obtain ⟨a,b⟩ := ih w rest t
      refine ⟨a,?_⟩
      intro s m n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · have ord := s.ordered
        have lo := (ih w rest s.start).1.mpr ⟨s,m,by simp [active,ord]⟩
        have hi := (ih w rest (s.stop-1)).1.mpr ⟨s,m,by simp [active]; omega⟩
        simp [active] at lo hi
        omega
      · exact b s m n hn

private theorem sorted (cuts : List Nat) :
    (cuts.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun x y : Nat => x ≤ y)
    (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)

theorem active_partition (w : Window) (cuts : List Nat) (t : Nat) :
    w.active t ↔ ∃ s ∈ w.partition cuts, s.active t :=
  (divide_spec w _ (sorted cuts) t).1

theorem partition_stable {w s : Window} {cuts : List Nat} (hs : s ∈ w.partition cuts)
    {t : Nat} (ht : s.active t) (n : Nat) (hn : n ∈ cuts) :
    n ≤ t ↔ n ≤ s.start := by
  have := (divide_spec w _ (sorted cuts) t).2 s hs n (by simpa using hn)
  simp [active] at ht
  omega

/-- Every piece ends at or before the start of each later piece. -/
theorem partition_ordered (w : Window) (cuts : List Nat) :
    (w.partition cuts).Pairwise (fun a b => a.stop ≤ b.start) := by
  unfold partition
  generalize cuts.mergeSort (· ≤ ·) = xs
  suffices h : ∀ v, (∀ s ∈ divide v xs, v.start ≤ s.start) ∧
      (divide v xs).Pairwise (fun a b => a.stop ≤ b.start) from (h w).2
  induction xs with
  | nil => simp [divide]
  | cons n ns ih =>
    intro v
    rw [divide]
    split
    · rename_i h
      obtain ⟨lower,rest⟩ := ih ⟨n,v.stop,h.2⟩
      rw [List.forall_mem_cons,List.pairwise_cons]
      exact ⟨⟨Nat.le_refl _,fun s m => Nat.le_trans (Nat.le_of_lt h.1) (lower s m)⟩,lower,rest⟩
    · exact ih v

/-- A tick belongs to exactly one piece of its original window, even with repeated cuts. -/
theorem partition_count (w : Window) (cuts : List Nat) (t : Nat) :
    ((w.partition cuts).filter (·.active t)).length = if w.active t then 1 else 0 := by
  unfold partition
  generalize cuts.mergeSort (· ≤ ·) = xs
  induction xs generalizing w with
  | nil => simp [divide,List.filter_cons]; split <;> rfl
  | cons n ns ih =>
    rw [divide]
    split
    · rw [List.filter_cons]
      split <;> simp only [List.length_cons,ih]
      all_goals simp only [active,Bool.and_eq_true,decide_eq_true_eq] at *; split <;> split <;> omega
    · exact ih w

theorem partition_cons (w : Window) (n : Nat) (ns : List Nat)
    (sorted : (n :: ns).Pairwise (· ≤ ·)) :
    w.partition (n :: ns) =
      if h : w.start < n ∧ n < w.stop then
        ⟨w.start,n,h.1⟩ :: partition ⟨n,w.stop,h.2⟩ ns
      else w.partition ns := by
  have tail := (List.pairwise_cons.mp sorted).2
  simp only [partition,List.mergeSort_of_pairwise (le := fun a b : Nat => a ≤ b)
    (sorted.imp (by simp)),List.mergeSort_of_pairwise (le := fun a b : Nat => a ≤ b)
    (tail.imp (by simp)),divide]

theorem partition_after (w : Window) (ns : List Nat) (late : ∀ n ∈ ns, w.stop ≤ n) :
    w.partition ns = [w] := by
  unfold partition
  have h : ∀ n ∈ ns.mergeSort (· ≤ ·), w.stop ≤ n := by simpa using late
  generalize ns.mergeSort (· ≤ ·) = xs at *
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [divide,dite_eq_right (by have := h n (by simp); omega)]
    exact ih fun x m => h x (.tail _ m)

theorem partition_start {w s : Window} {ns : List Nat} (m : s ∈ w.partition ns) :
    w.start ≤ s.start := by
  have := (w.active_partition ns s.start).mpr ⟨s,m,by simp [active,s.ordered]⟩
  simp [active] at this
  exact this.1

end Gamelib.Window
