import Gamelib.Core.Threshold.Basic

namespace Gamelib

/-- Each key identifies a group with a common loss in whole units.
Counts are absolute. Repeated entries contribute separately. -/
structure Compensation (K : Type) where
  counts : List (K × Nat)
  loss : K → Nat

namespace Compensation

variable {K : Type} (c : Compensation K)

/-- Pay only the portion of the loss above the chosen residual limit. -/
def payment (limit : Nat) (key : K) := c.loss key - limit

def cost (pay : K → Nat) := (c.counts.map fun p => pay p.1 * p.2).sum

/-- Largest unpaid loss among represented players. Empty groups do not count. -/
def worst (pay : K → Nat) :=
  (0 :: c.counts.map fun p => if p.2 = 0 then 0 else c.loss p.1 - pay p.1).max (by simp)

theorem worst_le_iff (pay : K → Nat) (limit : Nat) :
    c.worst pay ≤ limit ↔
      ∀ p ∈ c.counts, 0 < p.2 → c.payment limit p.1 ≤ pay p.1 := by
  simp only [worst,List.max_le_iff,List.forall_mem_cons,List.forall_mem_map,payment]
  constructor
  · rintro ⟨_,all⟩ p mem pos
    have := all p mem
    split at this <;> omega
  · intro h
    refine ⟨Nat.zero_le _,fun p mem => ?_⟩
    have := h p mem
    split <;> omega

theorem payment_bound (limit : Nat) : c.worst (c.payment limit) ≤ limit :=
  (c.worst_le_iff _ _).mpr fun _ _ _ => Nat.le_refl _

/-- Every policy meeting the limit spends at least this much. -/
theorem payment_minimal (limit : Nat) (pay : K → Nat) (ok : c.worst pay ≤ limit) :
    c.cost (c.payment limit) ≤ c.cost pay := by
  have h := (c.worst_le_iff _ _).mp ok
  clear ok
  unfold cost
  generalize c.counts = ps at *
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ (ih tail)
    by_cases pos : 0 < p.2
    · exact Nat.mul_le_mul_right _ (first pos)
    simp [Nat.eq_zero_of_not_pos pos]

theorem affordable_iff (limit budget : Nat) :
    c.cost (c.payment limit) ≤ budget ↔
      ∃ pay, c.cost pay ≤ budget ∧ c.worst pay ≤ limit := by
  constructor
  · exact fun h => ⟨_,h,c.payment_bound limit⟩
  · exact fun ⟨pay,price,ok⟩ => Nat.le_trans (c.payment_minimal limit pay ok) price

-- Evaluate each group's loss once, even when a lookup runs a full decision table.
private def schedule := c.counts.map fun p => (if p.2 = 0 then 0 else c.loss p.1,p.2)

private def spend (ps : List (Nat × Nat)) (limit : Nat) :=
  (ps.map fun p => (p.1-limit)*p.2).sum

private theorem spend_eq (limit : Nat) :
    spend c.schedule limit = c.cost (c.payment limit) := by
  simp only [spend,schedule,List.map_map,Function.comp_def,cost,payment]
  congr 1
  apply List.map_congr_left
  intro p _
  split <;> simp_all

/-- Smallest possible worst unpaid loss at the given total budget. -/
def minimumLoss (budget : Nat) :=
  let ps := c.schedule
  let high := (0 :: ps.map Prod.fst).max (by simp)
  Threshold.least (fun n => spend ps n ≤ budget) high

theorem minimumLoss_spec (budget : Nat) :
    let limit := c.minimumLoss budget
    c.cost (c.payment limit) ≤ budget ∧ c.worst (c.payment limit) = limit ∧
      ∀ pay, c.cost pay ≤ budget → limit ≤ c.worst pay := by
  let high := (0 :: c.schedule.map Prod.fst).max (by simp)
  let test := fun n => decide (spend c.schedule n ≤ budget)
  have check (n) : test n ↔ c.cost (c.payment n) ≤ budget := by simp [test,spend_eq]
  have upper : c.cost (c.payment high) ≤ budget := by
    rw [← spend_eq,spend]
    have zero (p : Nat × Nat) (m : p ∈ c.schedule) : (p.1-high)*p.2 = 0 := by
      have le : p.1 ≤ high := List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem m))
      rw [Nat.sub_eq_zero_of_le le,Nat.zero_mul]
    rw [List.map_congr_left zero]
    simp [List.map_const',List.sum_replicate_nat]
  have mono {a b : Nat} (ok : c.cost (c.payment a) ≤ budget) (le : a ≤ b) :
      c.cost (c.payment b) ≤ budget :=
    (c.affordable_iff b budget).mpr ⟨_,ok,Nat.le_trans (c.payment_bound a) le⟩
  obtain ⟨ok,least⟩ := Threshold.least_spec test _ check mono high upper
  have best (pay) (afford : c.cost pay ≤ budget) : c.minimumLoss budget ≤ c.worst pay :=
    least _ ((c.affordable_iff _ _).mpr ⟨pay,afford,Nat.le_refl _⟩)
  exact ⟨ok,Nat.le_antisymm (c.payment_bound _) (best _ ok),best⟩

/-- Players who need a positive payment at this limit. -/
def recipients (limit : Nat) :=
  (c.counts.map fun p => if limit < c.loss p.1 then p.2 else 0).sum

/-- Tightening the limit by one costs one unit per recipient at the tighter limit. -/
theorem cost_step (limit : Nat) :
    c.cost (c.payment limit) = c.cost (c.payment (limit+1)) + c.recipients limit := by
  unfold cost recipients payment
  generalize c.counts = xs
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    by_cases h : limit < c.loss p.1
    · have eq : c.loss p.1 - limit = (c.loss p.1 - (limit+1)) + 1 := by omega
      rw [ite_eq_left h,eq,Nat.succ_mul]
      omega
    · rw [ite_eq_right h,Nat.sub_eq_zero_of_le (by omega),Nat.sub_eq_zero_of_le (by omega)]
      omega

/-- At a positive optimum, unused funds cannot cover the next one-unit reduction. -/
theorem remaining_lt_recipients (budget limit : Nat) (h : c.minimumLoss budget = limit+1) :
    budget - c.cost (c.payment (limit+1)) < c.recipients limit := by
  obtain ⟨ok,_,least⟩ := c.minimumLoss_spec budget
  rw [h] at ok least
  have expensive : budget < c.cost (c.payment limit) := by
    apply Nat.lt_of_not_ge
    intro afford
    have bound := least (c.payment limit) afford
    have := c.payment_bound limit
    omega
  rw [c.cost_step] at expensive
  omega

end Compensation
end Gamelib
