import Gamelib.Core.Foundation.Sum
import Gamelib.Logic.Bands.Basic
import Gamelib.Time.Capacity.Peak.Basic

/-! Find the least natural number that maximizes the count or total weight of satisfied ranges. -/

namespace Gamelib.Band

variable {O : Type}

private def lastStart (rows : List (Band O)) :=
  (0 :: rows.map Band.first).max (by simp)

private def costs (weight : O → Nat) : Capacity O := ⟨0,weight⟩

private def bookings (rows : List (Band O)) (last : Nat) :=
  rows.filterMap fun r =>
    let stop := min (last+1) (r.stop.getD (last+1))
    if h : r.first < stop then some (Booking.mk () r.output ⟨r.first,stop,h⟩) else none

private theorem load_eq (weight : O → Nat) (rows : List (Band O)) (last t : Nat) :
    (costs weight).loadAt () (bookings rows last) t =
      (rows.map fun r => if r.accepts t ∧ t ≤ last then weight r.output else 0).sum := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have active : (r.first ≤ t ∧ t < min (last+1) (r.stop.getD (last+1))) ↔
        r.accepts t ∧ t ≤ last := by
      cases e : r.stop <;> simp [accepts,e] <;> omega
    simp only [costs,Capacity.loadAt,Capacity.load,Capacity.activeAt,bookings,sumBy_eq] at ih ⊢
    by_cases ok : r.first < min (last+1) (r.stop.getD (last+1))
    · simp only [List.filterMap_cons,dite_eq_left ok,List.filter_cons,Window.active,
        beq_self_eq_true,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq,
        List.map_cons,List.sum_cons,active] at ih ⊢
      split <;> simp only [List.map_cons,List.sum_cons,ih,Nat.zero_add]
    · have empty : ¬ (r.accepts t ∧ t ≤ last) := by rw [← active]; omega
      simp only [List.filterMap_cons,dite_eq_right ok,List.map_cons,List.sum_cons,
        empty,ite_false,Nat.zero_add,ih]

private theorem total_mono {rows : List (Band O)} {f g : Band O → Nat}
    (h : ∀ r ∈ rows, f r ≤ g r) : (rows.map f).sum ≤ (rows.map g).sum := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add h.1 (ih h.2)

/-- Sum the weights of all rows accepting the value, including repeated rows. -/
def acceptedWeight (weight : O → Nat) (rows : List (Band O)) (n : Nat) : Nat :=
  sumBy (fun r => if r.accepts n then weight r.output else 0) rows

/-- Choose the smallest value with maximum accepted weight. Each nonempty
range contributes its weight once, regardless of the size of that weight.
If all scores are zero, return zero. -/
def bestWeightedValue (weight : O → Nat) (rows : List (Band O)) : Nat :=
  (costs weight).peakTime () (bookings rows (lastStart rows))

theorem bestWeightedValue_spec (weight : O → Nat) (rows : List (Band O)) (n : Nat) :
    acceptedWeight weight rows n ≤ acceptedWeight weight rows (bestWeightedValue weight rows) ∧
    (acceptedWeight weight rows n = acceptedWeight weight rows (bestWeightedValue weight rows) →
      bestWeightedValue weight rows ≤ n) := by
  let last := lastStart rows
  let t := min n last
  have lower : acceptedWeight weight rows n ≤
      (costs weight).loadAt () (bookings rows last) t := by
    rw [load_eq,acceptedWeight,sumBy_eq]
    apply total_mono
    intro r mem
    have start : r.first ≤ last :=
      List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))
    split
    · rename_i yes
      have ok : r.accepts t ∧ t ≤ last := by
        cases h : r.stop <;> simp [accepts,h,t] at yes ⊢ <;> omega
      rw [ite_eq_left ok]
      exact Nat.le_refl _
    · exact Nat.zero_le _
  have upper : (costs weight).peak () (bookings rows last) ≤
      acceptedWeight weight rows (bestWeightedValue weight rows) := by
    rw [Capacity.peak,load_eq,acceptedWeight,sumBy_eq]
    apply total_mono
    intro r _
    split
    · rename_i yes
      rw [bestWeightedValue,ite_eq_left yes.1]
      exact Nat.le_refl _
    · exact Nat.zero_le _
  obtain ⟨bound,first⟩ := (costs weight).peak_spec () (bookings rows last) t
  refine ⟨by omega,fun eq => ?_⟩
  exact Nat.le_trans (first (by omega)) (Nat.min_le_left n last)

private theorem count_weight (rows : List (Band O)) (n : Nat) :
    acceptedWeight (fun _ => 1) rows n = rows.countP (fun r => r.accepts n) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [acceptedWeight,sumBy_eq,List.map_cons,List.sum_cons,List.countP_cons] at ih ⊢
    rw [ih,Nat.add_comm]

/-- Choose the smallest value accepted by the most rows, counting duplicates
separately. Empty ranges contribute nothing. If no row accepts a value, return
zero. Only starts and stops up through the last start can improve the result. -/
def bestValue (rows : List (Band O)) : Nat :=
  bestWeightedValue (fun _ => 1) rows

theorem bestValue_spec (rows : List (Band O)) (n : Nat) :
    rows.countP (fun r => r.accepts n) ≤ rows.countP (fun r => r.accepts (bestValue rows)) ∧
    (rows.countP (fun r => r.accepts n) = rows.countP (fun r => r.accepts (bestValue rows)) →
      bestValue rows ≤ n) := by
  simpa only [count_weight,bestValue] using bestWeightedValue_spec (fun _ => 1) rows n

end Gamelib.Band
