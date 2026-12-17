import Gamelib.Time.Schedule.Window

namespace Gamelib.Window

private def scan (cursor : Nat) : List Window → Nat
  | [] => cursor
  | w :: ws => if w.start ≤ cursor then scan (max cursor w.stop) ws else cursor

private theorem scan_spec (ws : List Window) (cursor : Nat)
    (sorted : ws.Pairwise fun a b => a.start ≤ b.start) :
    cursor ≤ scan cursor ws ∧
    (∀ t, cursor ≤ t → t < scan cursor ws → ∃ w ∈ ws, w.active t) ∧
    ∀ w ∈ ws, ¬w.active (scan cursor ws) := by
  induction ws generalizing cursor with
  | nil => simp [scan]
  | cons w ws ih =>
    obtain ⟨order,tail⟩ := List.pairwise_cons.mp sorted
    rw [scan]
    split
    · obtain ⟨le,cover,stop⟩ := ih (max cursor w.stop) tail
      refine ⟨by omega,?_,?_⟩
      · intro t lo hi
        by_cases h : t < w.stop
        · exact ⟨w,by simp,by simp [active,h]; omega⟩
        obtain ⟨v,m,a⟩ := cover t (by omega) hi
        exact ⟨v,List.mem_cons_of_mem _ m,a⟩
      · intro v m
        rcases List.mem_cons.mp m with rfl | m
        · simp [active]; omega
        exact stop v m
    · refine ⟨Nat.le_refl _,by intros; omega,?_⟩
      intro v m
      rcases List.mem_cons.mp m with rfl | m
      · simp [active]; omega
      have := order v m
      simp [active]; omega

/-- The first tick at or after start outside all windows. -/
def coveredUntil (ws : List Window) (start : Nat) :=
  scan start (ws.mergeSort fun a b => a.start ≤ b.start)

theorem coveredUntil_spec (ws : List Window) (start : Nat) :
    start ≤ coveredUntil ws start ∧
    (∀ t, start ≤ t → t < coveredUntil ws start → ∃ w ∈ ws, w.active t) ∧
    ∀ w ∈ ws, ¬w.active (coveredUntil ws start) := by
  have order := List.pairwise_mergeSort (le := fun a b : Window => a.start ≤ b.start)
    (by simp; intros; omega) (by simp; intros; omega) ws
  simp only [decide_eq_true_eq] at order
  simpa only [coveredUntil,List.mem_mergeSort] using scan_spec _ start order

theorem coveredUntil_iff (ws : List Window) (start stop : Nat) :
    stop ≤ coveredUntil ws start ↔ ∀ t, start ≤ t → t < stop → ∃ w ∈ ws, w.active t := by
  obtain ⟨le,cover,miss⟩ := coveredUntil_spec ws start
  refine ⟨fun h t lo hi => cover t lo (by omega),fun h => ?_⟩
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨w,m,a⟩ := h _ le (by omega)
  exact miss w m a

end Gamelib.Window
