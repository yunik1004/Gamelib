import Gamelib.Core.Foundation.Lists
import Gamelib.Time.Acquisition
import Gamelib.Verification.Assignment.Optimization.Costs
import Gamelib.Verification.Assignment.Shared

/-! Minimize total or rolling acquisition costs, including earlier scene loads. -/

namespace Gamelib.Assignment

variable {A I K : Type} [DecidableEq I] [DecidableEq K]
  (owner : I) (schedule : A → List (Booking I K)) (size : K → Nat)

private def bookedKeys (initial : List K) (accept : Nat → Bool) (a : A) :=
  ((schedule a).filter fun b =>
    b.owner == owner && decide (b.task ∉ initial) && accept b.slot.start).map Booking.task

private theorem booked_acquired (initial : List K) (accept : Nat → Bool) (xs : List A)
    (k : K) (mem : k ∈ sharedKeys (bookedKeys owner schedule initial accept) xs) :
    ∃ t, (t,k) ∈ Capacity.acquisitionsFrom owner (xs.flatMap schedule) initial ∧
      ∃ start ≥ t, accept start := by
  obtain ⟨a,ha,used⟩ := (mem_sharedKeys _ k xs).mp mem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
  obtain ⟨hit,test⟩ := List.mem_filter.mp hb
  obtain ⟨both,ok⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨pool,fresh⟩ := Bool.and_eq_true_iff.mp both
  have active : b.task ∈ Capacity.activeAt owner (xs.flatMap schedule) b.slot.start := by
    exact List.mem_map.mpr ⟨b,List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨a,ha,hit⟩,by simp [pool,Window.active,b.slot.ordered]⟩,rfl⟩
  obtain ⟨t,le,load⟩ := Capacity.acquired_of_active owner _ _ _ active
  exact ⟨t,List.mem_filter.mpr ⟨load,decide_eq_true (.inr (of_decide_eq_true fresh))⟩,
    _,le,ok⟩

private theorem booked_le_acquisition (initial : List K) (xs : List A) :
    (Objective.shared (bookedKeys owner schedule initial (fun _ => true)) size).score xs ≤
      Capacity.acquisitionCostFrom owner (xs.flatMap schedule) initial size := by
  apply sum_le_of_nodup_subset size (eraseDups_nodup _)
  intro k mem
  obtain ⟨t,load,_⟩ := booked_acquired owner schedule initial (fun _ => true) xs k mem
  exact List.mem_map.mpr ⟨(t,k),load,rfl⟩

/-- Minimize the cost of loading resources given the keys present before tick zero.
A later choice can bridge an idle interval. The bound skips initial keys
and charges each other required key once. -/
def Objective.acquisitionsFrom (initial : List K) (price : K → Nat) : Objective A where
  score xs := Capacity.acquisitionCostFrom owner (xs.flatMap schedule) initial price
  bound := (Objective.shared (bookedKeys owner schedule initial (fun _ => true)) price).bound
  lower := by
    intro rev rows xs picks
    exact Nat.le_trans ((Objective.shared (bookedKeys owner schedule initial (fun _ => true)) price).lower rev picks)
      (booked_le_acquisition owner schedule price initial _)

/-- Minimize loading costs for an initially empty pool. -/
def Objective.acquisitions (price : K → Nat) : Objective A where
  score xs := Capacity.acquisitionCost owner (xs.flatMap schedule) price
  bound := (Objective.acquisitionsFrom owner schedule [] price).bound
  lower := by
    intro rev rows xs picks
    exact Nat.le_trans ((Objective.acquisitionsFrom owner schedule [] price).lower rev picks)
      (Capacity.acquisitionCostFrom_le owner _ [] price)

private theorem first_window_le_peak (initial : List K) (width : Nat) (xs : List A) :
    (Objective.shared (bookedKeys owner schedule initial (· < width)) size).score xs ≤
      (Capacity.mk 0 size).peak owner
        (Capacity.acquisitionWindows owner (xs.flatMap schedule) initial width) := by
  apply Nat.le_trans _ ((Capacity.mk 0 size).peak_spec owner _ (width-1)).1
  rw [Capacity.loadAt,Capacity.activeAt_acquisitionWindows]
  apply sum_le_of_nodup_subset size (eraseDups_nodup _)
  intro k mem
  obtain ⟨t,load,start,le,ok⟩ := booked_acquired owner schedule initial (· < width) xs k mem
  have lt : start < width := of_decide_eq_true ok
  exact List.mem_map.mpr ⟨(t,k),List.mem_filter.mpr ⟨load,by simp; omega⟩,rfl⟩

/-- Minimize the maximum loading cost in any rolling window. A width of one
limits simultaneous loads. The first window bounds the cost of required keys
absent from the initial pool, even if later choices bridge idle periods. -/
def Objective.peakAcquisitions (initial : List K) (width : Nat) (price : K → Nat) : Objective A where
  score xs := (Capacity.mk 0 price).peak owner
    (Capacity.acquisitionWindows owner (xs.flatMap schedule) initial width)
  bound := (Objective.shared (bookedKeys owner schedule initial (· < width)) price).bound
  lower := by
    intro rev rows xs picks
    apply Nat.le_trans _ (first_window_le_peak owner schedule price initial width _)
    exact (Objective.shared (bookedKeys owner schedule initial (· < width)) price).lower rev picks

theorem peakAcquisitions_le_iff (initial : List K) (width : Nat) (xs : List A) (limit : Nat) :
    (Objective.peakAcquisitions owner schedule initial width size).score xs ≤ limit ↔
      ∀ t, ((((Capacity.acquisitionsFrom owner (xs.flatMap schedule) initial).filter fun p =>
        p.1 ≤ t && t < p.1 + width).map Prod.snd).map size).sum ≤ limit := by
  let windows := Capacity.acquisitionWindows owner (xs.flatMap schedule) initial width
  change (Capacity.mk 0 size).peak owner windows ≤ limit ↔ _
  simp only [← Capacity.activeAt_acquisitionWindows]
  exact ⟨fun h t => Nat.le_trans ((Capacity.mk 0 size).peak_spec owner windows t).1 h,
    fun h => h ((Capacity.mk 0 size).peakTime owner windows)⟩

variable (budget : LoadBudget I K)

/-- Minimize peak loading cost on the new scene's clock. Include charges
from earlier scenes until their rolling windows expire. -/
def Objective.peakAcquisitionsWithHistory (price : K → Nat) : Objective A where
  score xs := (Capacity.mk 0 price).peak budget.owner (budget.windows (xs.flatMap schedule))
  bound rev rows :=
    max ((Capacity.mk 0 price).loadAt budget.owner budget.prior 0)
      ((Objective.peakAcquisitions budget.owner schedule budget.initial budget.width price).bound
        rev rows)
  lower := by
    intro rev rows xs picks
    let pool := Capacity.mk 0 price
    let selected := rev.reverse ++ xs
    have bound := fun t => (pool.peak_spec budget.owner (budget.windows (selected.flatMap schedule)) t).1
    simp only [pool,LoadBudget.load_windows] at bound
    apply Nat.max_le.mpr
    constructor
    · exact Nat.le_trans (Nat.le_add_right ..) (bound 0)
    · apply Nat.le_trans
        ((Objective.peakAcquisitions budget.owner schedule budget.initial budget.width price).lower
          rev picks)
      let fresh := Capacity.acquisitionWindows budget.owner (selected.flatMap schedule)
        budget.initial budget.width
      exact Nat.le_trans (Nat.le_add_left ..) (bound (pool.peakTime budget.owner fresh))

theorem peakAcquisitionsWithHistory_le_iff (xs : List A) (limit : Nat) :
    (Objective.peakAcquisitionsWithHistory schedule budget size).score xs ≤ limit ↔
      ∀ t, (Capacity.mk 0 size).loadAt budget.owner budget.prior t +
        (Capacity.mk 0 size).loadAt budget.owner
          (Capacity.acquisitionWindows budget.owner (xs.flatMap schedule) budget.initial budget.width) t
          ≤ limit := by
  simp only [← LoadBudget.load_windows]
  let pool := Capacity.mk 0 size
  let windows := budget.windows (xs.flatMap schedule)
  exact ⟨fun h t => Nat.le_trans (pool.peak_spec budget.owner windows t).1 h,
    fun h => h (pool.peakTime budget.owner windows)⟩

end Gamelib.Assignment
