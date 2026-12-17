import Gamelib.Core.Probability.Compact
import Gamelib.Core.Probability.Bind
import Gamelib.Core.Tickets.Rank

/-! List positive outcome probabilities and relate them to drawable tickets. -/

namespace Gamelib.Distribution

variable {A B : Type}

/-- With one row per outcome, its probability is its share of the total weight. -/
theorem probability_entry [DecidableEq A] (d : Distribution A)
    (unique : (d.entries.map Prod.fst).Nodup) {a : A} {n : Nat} (mem : (a,n) ∈ d.entries) :
    d.probability (· == a) = (n : Rat) / (d.entries.map Prod.snd).sum := by
  rw [probability_eq_tickets]
  rw [matchingTickets, countTickets_of_mem d.entries unique (a,n) mem]

/-- Exact probabilities for all reachable outcomes in first occurrence order. -/
def rates [DecidableEq A] (d : Distribution A) : List (A × Rat) :=
  let entries := d.compact.entries
  let total := (entries.map Prod.snd).sum
  entries.map fun (a,n) => (a,(n : Rat) / total)

private def ratesTR [DecidableEq A] (d : Distribution A) : List (A × Rat) :=
  let entries := d.compact.entries
  let total := totalWeight entries
  entries.map fun (a,n) => (a,(n : Rat) / total)

@[csimp] private theorem rates_eq : @rates = @ratesTR := rfl

theorem rates_nodup [DecidableEq A] (d : Distribution A) :
    (d.rates.map Prod.fst).Nodup := by
  simpa only [rates,List.map_map,Function.comp_def] using d.compact_nodup

theorem mem_rates_iff [DecidableEq A] (d : Distribution A) (a : A) (p : Rat) :
    (a,p) ∈ d.rates ↔ 0 < p ∧ d.probability (· == a) = p := by
  rw [← d.probability_compact]
  constructor
  · intro mem
    obtain ⟨⟨x,n⟩,row,eq⟩ := List.mem_map.mp mem
    cases eq
    refine ⟨?_,d.compact.probability_entry d.compact_nodup row⟩
    rw [Rat.lt_div_iff (Rat.natCast_pos.mpr d.compact.positive),Rat.zero_mul,Rat.natCast_pos]
    exact d.compact_positive _ row
  · rintro ⟨pos,rfl⟩
    have hit : a ∈ d.compact.entries.map Prod.fst := by
      apply Classical.byContradiction
      intro absent
      rw [probability_eq_tickets,matchingTickets,countTickets_absent _ _ absent] at pos
      rw [Rat.lt_div_iff (Rat.natCast_pos.mpr d.compact.positive),Rat.zero_mul] at pos
      simp at pos
    obtain ⟨⟨x,n⟩,row,rfl⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨(x,n),row,Prod.ext rfl
      (d.compact.probability_entry d.compact_nodup row).symm⟩

/-- Grouping outcomes adds the probabilities of all outcomes in the group. -/
theorem mem_rates_map_iff [DecidableEq B] (d : Distribution A) (group : A → B) (b : B) (p : Rat) :
    (b,p) ∈ (d.map group).rates ↔ 0 < p ∧ d.probability (fun a => group a == b) = p := by
  rw [mem_rates_iff,probability,expectation_map]
  rfl

/-- Adding the rates for any selected outcomes recovers their event probability. -/
theorem sum_filter_rates [DecidableEq A] (d : Distribution A) (event : A → Bool) :
    ((d.rates.filter (fun x => event x.1)).map Prod.snd).sum = d.probability event := by
  rw [← d.probability_compact,probability_eq_tickets,matchingTickets,countTickets]
  unfold rates
  dsimp only
  generalize (d.compact.entries.map Prod.snd).sum = total
  generalize d.compact.entries = xs
  induction xs with
  | nil => simp [Rat.div_def,Rat.zero_mul]
  | cons x xs ih =>
    cases h : event x.1 <;>
      simp [h,ih,Rat.natCast_add]
    rw [Rat.div_def,Rat.div_def,Rat.div_def,Rat.add_mul]

theorem sum_rates [DecidableEq A] (d : Distribution A) :
    (d.rates.map Prod.snd).sum = 1 := by
  have all := d.sum_filter_rates (fun _ => true)
  rw [probability_eq_tickets,matchingTickets,countTickets] at all
  rw [List.filter_eq_self.mpr (by simp)] at all
  rw [all]
  simp only [ite_true]
  rw [Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive))]

/-- A nonnegative score averages to zero exactly when every drawable outcome
scores zero. Rows with zero weight impose no condition. -/
theorem expectation_eq_zero_iff_draw [DecidableEq A] (d : Distribution A)
    (f : A → Rat) (nonneg : ∀ a, 0 ≤ f a) :
    d.expectation f = 0 ↔ ∀ t a, d.draw? t = some a → f a = 0 := by
  constructor
  · intro zero t a hit
    have pos : 0 < d.probability (· == a) :=
      (probability_pos_iff_draw _ _).mpr ⟨t,by simp [hit]⟩
    have le := d.expectation_mono (f := fun x => f a * (if x == a then 1 else 0))
      (g := f) (by
        intro x _
        by_cases same : x = a
        · simp [same]
        · simpa [same] using nonneg x)
    rw [expectation_mul_const,zero] at le
    exact Rat.le_antisymm (Rat.not_lt.mp fun gt =>
      Rat.not_le.mpr (Rat.mul_pos gt pos) le) (nonneg a)
  · intro zero
    rw [← d.expectation_compact]
    have eq : d.compact.expectation f = d.compact.expectation (fun _ => 0) := by
      apply Rat.le_antisymm
      · apply expectation_mono
        intro a mem
        obtain ⟨⟨b,n⟩,row,rfl⟩ := List.mem_map.mp mem
        have pos : 0 < d.probability (· == b) := by
          rw [← d.probability_compact,d.compact.probability_entry d.compact_nodup row,
            Rat.lt_div_iff (Rat.natCast_pos.mpr d.compact.positive),Rat.zero_mul,Rat.natCast_pos]
          exact d.compact_positive _ row
        obtain ⟨t,hit⟩ := (probability_pos_iff_draw _ _).mp pos
        cases draw : d.draw? t <;> simp [draw] at hit
        subst_vars
        simp [zero _ _ draw]
      · exact expectation_mono _ fun a _ => nonneg a
    rw [eq,expectation_zero]

end Gamelib.Distribution
