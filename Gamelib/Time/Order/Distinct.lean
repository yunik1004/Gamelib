import Gamelib.Time.Order
import Gamelib.Core.Grouping.Distinct

namespace Gamelib.TimeOrder

/-- List each input tick once, in increasing order. -/
def distinctTicks (times : List Nat) := TimeOrder.sort id (distinctFirst times)

theorem distinctTicks_ordered (times : List Nat) :
    (distinctTicks times).Pairwise (· < ·) := by
  let ts := distinctFirst times
  have sorted : (distinctTicks times).Pairwise (· ≤ ·) :=
    TimeOrder.sort_ordered id ts
  have nd : ts.Nodup := distinctFirst_nodup _
  have unique : (distinctTicks times).Nodup := (TimeOrder.sort_perm id ts).nodup_iff.mpr nd
  exact (sorted.and unique).imp (by simp; intros; omega)

theorem mem_distinctTicks (t : Nat) (times : List Nat) :
    t ∈ distinctTicks times ↔ t ∈ times := by
  rw [distinctTicks,mem_sort,distinctFirst_eq,List.mem_eraseDups]

end Gamelib.TimeOrder
