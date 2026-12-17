import Gamelib.Core.Foundation.Sum
import Gamelib.Core.Probability.Conditional
import Gamelib.Core.Deck.Probability
import Gamelib.Core.Compensation
import Gamelib.Logic.Bands.Diff

namespace Gamelib.Band

/-- A changed range and its share of the entire input population. -/
structure Impact (O : Type) where
  range : Band (Option O × Option O)
  share : Rat

variable {O : Type}

/-- Sum per-input effects over changed ranges. Unchanged inputs contribute zero. -/
def weightedImpact (report : List (Impact O)) (score : Option O → Option O → Rat) :=
  sumBy (fun row => score row.range.output.1 row.range.output.2 * row.share) report
/-- Fraction of all inputs that change and pass the supplied test. -/
def affectedShare (report : List (Impact O)) (test : Option O → Option O → Bool := fun _ _ => true) :=
  weightedImpact report fun a b => if test a b then 1 else 0

/-- Expected change per input. The caller supplies the value of a missing rule. -/
def meanChange (report : List (Impact O)) (value : Option O → Rat) :=
  weightedImpact report fun a b => value b - value a

/-- Count players by input and compute their individual losses in whole units.
A gain at one input never offsets a loss at another. -/
def compensation (old new : List (Band O)) (value : Option O → Nat)
    (counts : List (Nat × Nat)) : Compensation Nat :=
  ⟨counts,fun n => value ((table old).run n) - value ((table new).run n)⟩

theorem compensation_iff (old new : List (Band O)) (value : Option O → Nat)
    (counts : List (Nat × Nat)) (pay : Nat → Nat) (limit : Nat) :
    (compensation old new value counts).worst pay ≤ limit ↔
      ∀ p ∈ counts, 0 < p.2 →
        value ((table old).run p.1) ≤ value ((table new).run p.1) + pay p.1 + limit := by
  rw [Compensation.worst_le_iff]
  simp only [compensation,Compensation.payment]
  constructor <;> intro h p m pos <;> have := h p m pos <;> omega

variable [DecidableEq O] (before after : List (Band O)) (population : Distribution Nat)

/-- Retain every changed range, even if it has zero weight in this population. -/
def impact : List (Impact O) :=
  (diff before after).map fun r => ⟨r,population.probability r.accepts⟩

omit [DecidableEq O] in
private theorem weighted_ranges (rs : List (Band (Option O × Option O)))
    (score : Option O → Option O → Rat) :
    weightedImpact (rs.map fun r => ⟨r,population.probability r.accepts⟩) score =
      population.expectation (fun n =>
        (((rs.filter (·.accepts n)).map Band.output).map fun p => score p.1 p.2).sum) := by
  induction rs with
  | nil => exact population.expectation_zero.symm
  | cons r rs ih =>
    have eq (n : Nat) :
        ((((r::rs).filter (·.accepts n)).map Band.output).map fun p => score p.1 p.2).sum =
        score r.output.1 r.output.2 * (if r.accepts n then 1 else 0) +
          (((rs.filter (·.accepts n)).map Band.output).map fun p => score p.1 p.2).sum := by
      cases h : r.accepts n <;> simp [h,Rat.zero_add,Rat.mul_one,Rat.mul_zero]
    simp only [eq,Distribution.expectation_add,Distribution.expectation_mul_const,← ih]
    rfl

theorem weightedImpact_eq (score : Option O → Option O → Rat) :
    weightedImpact (impact before after population) score =
      population.expectation (fun n =>
        let a := (table before).run n
        let b := (table after).run n
        if a = b then 0 else score a b) := by
  rw [impact,weighted_ranges]
  congr 1
  funext n
  rw [diff_spec]
  unfold differenceAt
  dsimp only
  split <;> simp [Rat.add_zero]

/-- Mean payment over the whole population when each player may lose at
most `limit` whole units. The default restores the original reward. -/
def meanPayment (report : List (Impact O)) (value : Option O → Nat) (limit : Nat := 0) :=
  weightedImpact report fun a b => ((value a - value b - limit : Nat) : Rat)

/-- A report computed with absolute player counts recovers the exact cost. -/
theorem meanPayment_total (value : Option O → Nat) (limit : Nat) :
    let c := compensation before after value population.entries
    meanPayment (impact before after population) value limit *
        ((population.entries.map Prod.snd).sum : Rat) = (c.cost (c.payment limit) : Rat) := by
  dsimp only
  rw [meanPayment,weightedImpact_eq]
  let c := compensation before after value population.entries
  refine Eq.trans ?_ (population.expectation_nat_total (c.payment limit))
  congr 2
  funext n
  dsimp only [c,Compensation.payment,compensation]
  split
  · rename_i eq
    simp [eq]
  · rfl

theorem affectedShare_eq (test : Option O → Option O → Bool) :
    affectedShare (impact before after population) test =
      population.probability (fun n =>
        let a := (table before).run n
        let b := (table after).run n
        a != b && test a b) := by
  rw [affectedShare,weightedImpact_eq,Distribution.probability]
  congr 1
  funext n
  by_cases eq : (table before).run n = (table after).run n <;> simp [eq]

/-- Fraction of the population receiving a positive payment. -/
def recipientShare (report : List (Impact O)) (value : Option O → Nat) (limit : Nat := 0) :=
  affectedShare report fun a b => decide (limit < value a - value b)

theorem recipientShare_total (value : Option O → Nat) (limit : Nat) :
    recipientShare (impact before after population) value limit *
        ((population.entries.map Prod.snd).sum : Rat) =
      ((compensation before after value population.entries).recipients limit : Rat) := by
  rw [recipientShare,affectedShare_eq,Distribution.probability_eq_tickets,
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr population.positive))]
  unfold Distribution.matchingTickets Distribution.countTickets Compensation.recipients
  congr 2
  apply List.map_congr_left
  intro p _
  by_cases eq : (table before).run p.1 = (table after).run p.1 <;> simp [eq,compensation]
  congr 1

theorem meanChange_eq (value : Option O → Rat) :
    meanChange (impact before after population) value =
      population.expectation (fun n => value ((table after).run n)) -
      population.expectation (fun n => value ((table before).run n)) := by
  rw [meanChange,weightedImpact_eq]
  apply Rat.add_right_cancel (population.expectation (fun n => value ((table before).run n)))
  rw [Rat.sub_add_cancel,← Distribution.expectation_add]
  congr 1
  funext n
  dsimp only
  split
  · rename_i eq
    rw [eq,Rat.zero_add]
  · exact Rat.sub_add_cancel

/-- Mean change among the affected inputs selected by the test. No positive
weight in that group gives none, even if the changed ranges are nonempty. -/
def meanAmong? (report : List (Impact O)) (value : Option O → Rat)
    (test : Option O → Option O → Bool := fun _ _ => true) : Option Rat :=
  let share := affectedShare report test
  if 0 < share then
    some (weightedImpact report (fun a b => if test a b then value b - value a else 0) / share)
  else none

theorem meanAmong_eq (value : Option O → Rat) (test : Option O → Option O → Bool) :
    meanAmong? (impact before after population) value test =
      (population.given (fun n =>
        let a := (table before).run n
        let b := (table after).run n
        a != b && test a b)).map fun group =>
          group.expectation fun n => value ((table after).run n) - value ((table before).run n) := by
  let event := fun n =>
    let a := (table before).run n
    let b := (table after).run n
    a != b && test a b
  rw [meanAmong?,affectedShare_eq,weightedImpact_eq]
  have ok := population.given_isSome event
  cases hit : population.given event with
  | none =>
    rw [hit] at ok
    exact ite_eq_right (fun h => Bool.false_ne_true (ok.mpr h))
  | some group =>
    rw [hit] at ok
    rw [ite_eq_left (ok.mp rfl),Option.map_some,Distribution.expectation_given hit]
    congr 3
    funext n
    by_cases eq : (table before).run n = (table after).run n <;> simp [event,eq]

end Gamelib.Band
