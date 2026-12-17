import Gamelib.Core.BudgetIndex
import Gamelib.Time.Schedule.Window

/-! Check whether one original window contains a query without merging neighbors. -/

namespace Gamelib.Window

/-- A search over the original intervals, including duplicates. -/
structure EnclosureIndex where
  private mk ::
  private rows : BudgetIndex Window

/-- Give later stops priority, keeping input order for equal stops. -/
@[noinline] def prepareEnclosures (xs : List Window) : EnclosureIndex :=
  ⟨BudgetIndex.inOrder Window.start (xs.mergeSort fun a b => b.stop ≤ a.stop)⟩

/-- Return the enclosing input with the latest stop, or none if no single
input contains the entire query. Equal endpoints are allowed. -/
def EnclosureIndex.lookup? (idx : EnclosureIndex) (q : Window) :=
  (idx.rows.lookup q.start).filter fun w => q.stop ≤ w.stop

private theorem find_enclosing (xs : List Window) (q : Window)
    (ord : xs.Pairwise (fun a b => b.stop ≤ a.stop)) :
    (xs.find? fun w => w.start ≤ q.start).filter (fun w => q.stop ≤ w.stop) =
      xs.find? (fun w => w.start ≤ q.start && q.stop ≤ w.stop) := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases lo : w.start ≤ q.start
    · by_cases hi : q.stop ≤ w.stop
      · simp [lo,hi]
      · have miss : ws.find? (fun v => v.start ≤ q.start && q.stop ≤ v.stop) = none := by
          apply List.find?_eq_none.mpr
          intro v m
          have := first v m
          simp [show ¬q.stop ≤ v.stop by omega]
        simp [lo,hi,miss]; omega
    · simp [lo,ih tail]

theorem prepareEnclosures_lookup? (xs : List Window) (q : Window) :
    (prepareEnclosures xs).lookup? q =
      (xs.mergeSort fun a b => b.stop ≤ a.stop).find?
        (fun w => w.start ≤ q.start && q.stop ≤ w.stop) := by
  rw [EnclosureIndex.lookup?,prepareEnclosures]
  simp only [BudgetIndex.lookup_inOrder]
  apply find_enclosing
  exact (List.pairwise_mergeSort (le := fun a b : Window => b.stop ≤ a.stop)
    (by simp; intros; omega) (by simp; intros; omega) xs).imp (by simp)

theorem prepareEnclosures_spec {xs : List Window} {q w : Window}
    (found : (prepareEnclosures xs).lookup? q = some w) :
    w ∈ xs ∧ w.start ≤ q.start ∧ q.stop ≤ w.stop := by
  rw [prepareEnclosures_lookup?] at found
  exact ⟨by simpa using List.mem_of_find?_eq_some found,
    by simpa using List.find?_some found⟩

theorem prepareEnclosures_isSome (xs : List Window) (q : Window) :
    ((prepareEnclosures xs).lookup? q).isSome =
      xs.any (fun w => w.start ≤ q.start && q.stop ≤ w.stop) := by
  apply Bool.eq_iff_iff.mpr
  simp [prepareEnclosures_lookup?,List.find?_isSome]

theorem prepareEnclosures_eq_none (xs : List Window) (q : Window) :
    (prepareEnclosures xs).lookup? q = none ↔
      ¬∃ w ∈ xs, w.start ≤ q.start ∧ q.stop ≤ w.stop := by
  simp [prepareEnclosures_lookup?,List.find?_eq_none]

end Gamelib.Window
