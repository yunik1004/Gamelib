import Gamelib.Core.Probability.Rates
import Gamelib.Core.Probability.RatesIndexed
import Gamelib.Core.Tickets.Count
import Gamelib.Verification.TableAudit
import Gamelib.Presentation.Localization

/-! Format exact reward probabilities, check displayed labels and bound text length. -/

namespace Gamelib.ProbabilityText

/-- Maximum character count for a probability with reduced denominator at most
`limit`. No probability has denominator zero. -/
def budget (limit : Nat) : Nat :=
  if limit ≤ 1 then limit else (limit-1).repr.length + 1 + limit.repr.length

private theorem digits_mono {a b : Nat} (le : a ≤ b) : a.repr.length ≤ b.repr.length := by
  exact (Nat.length_repr_le_iff Nat.length_repr_pos).mpr
    (Nat.lt_of_le_of_lt le ((Nat.length_repr_le_iff Nat.length_repr_pos).mp (Nat.le_refl _)))

private theorem width (p : Rat) (lo : 0 ≤ p) :
    (toString p).length = if p.den = 1 then p.num.toNat.repr.length
      else p.num.toNat.repr.length + 1 + p.den.repr.length := by
  change (if p.den = 1 then toString p.num else toString p.num ++ "/" ++ toString p.den).length = _
  have nn := Rat.num_nonneg.mpr lo
  cases h : p.num with
  | ofNat n =>
    split
    · rfl
    · rw [String.length_append,String.length_append]
      rfl
  | negSucc => omega

theorem length_le_budget {p : Rat} {limit : Nat} (lo : 0 ≤ p) (hi : p ≤ 1)
    (bound : p.den ≤ limit) : (toString p).length ≤ budget limit := by
  have pos := p.den_pos
  have unit : 1 ≤ budget limit := by unfold budget; split <;> omega
  rcases Rat.le_iff_lt_or_eq.mp hi with lt | rfl
  · rw [Rat.lt_iff] at lt
    simp at lt
    rw [width p lo]
    split
    · have zero : p.num.toNat = 0 := by omega
      rw [zero]
      exact unit
    · rw [budget,ite_eq_right (by omega)]
      exact Nat.add_le_add (Nat.add_le_add_right (digits_mono (by omega)) 1) (digits_mono bound)
  · exact unit

/-- The bound is attained by the fraction immediately below one on the
`limit`-ticket grid. -/
theorem attainable {limit : Nat} (pos : 0 < limit) :
    ∃ p : Rat, 0 ≤ p ∧ p ≤ 1 ∧ p.den ≤ limit ∧ (toString p).length = budget limit := by
  cases limit with
  | zero => contradiction
  | succ n =>
    let p : Rat := ⟨n,n+1,by omega,by simp [Nat.Coprime]⟩
    have lo : 0 ≤ p := Rat.num_nonneg.mp (Int.natCast_nonneg n)
    refine ⟨p,lo,?_,Nat.le_refl _,?_⟩
    · simp [Rat.le_iff,p]; omega
    · rw [width p lo]
      cases n with
      | zero => simp [p,budget]; rfl
      | succ n => simp [p,budget]

/-- Reserve a slot for any event in this ticket table. -/
theorem distribution_length_le {A : Type} (d : Distribution A) (event : A → Bool) :
    (toString (d.probability event)).length ≤ budget (d.entries.map Prod.snd).sum :=
  length_le_budget (d.probability_bounds event).1 (d.probability_bounds event).2
    (d.probability_den_le event)

/-- Each slot may vary independently. Repeated occurrences of one slot
always display the same probability. -/
theorem extent_iff {V : Type} (parts : List (TextPart V)) (limit : V → Nat)
    (positive : ∀ v ∈ TextPart.slots parts, 0 < limit v) (space : Nat) :
    TextPart.extent parts String.length (fun v => budget (limit v)) ≤ space ↔
      ∀ p : V → Rat, (∀ v ∈ TextPart.slots parts,
        0 ≤ p v ∧ p v ≤ 1 ∧ (p v).den ≤ limit v) →
        (TextPart.format parts (fun v => toString (p v))).length ≤ space := by
  constructor
  · intro fits p ok
    refine Nat.le_trans (TextPart.format_length_le _ _ _ ?_) fits
    intro v mem
    obtain ⟨lo,hi,bound⟩ := ok v mem
    exact length_le_budget lo hi bound
  · intro fits
    have witness (v : V) : ∃ q : Rat, v ∈ TextPart.slots parts →
        0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ limit v ∧ (toString q).length = budget (limit v) := by
      by_cases h : v ∈ TextPart.slots parts
      · obtain ⟨q,ok⟩ := attainable (positive v h)
        exact ⟨q,fun _ => ok⟩
      · exact ⟨0,fun mem => (h mem).elim⟩
    let p := fun v => Classical.choose (witness v)
    have spec := fun v mem => Classical.choose_spec (witness v) mem
    have ok := fits p fun v mem =>
      ⟨(spec v mem).1,(spec v mem).2.1,(spec v mem).2.2.1⟩
    rw [TextPart.format_length_eq parts _ (fun v => budget (limit v))
      (fun v mem => (spec v mem).2.2.2)] at ok
    exact ok

variable {A : Type} [DecidableEq A] (d : Distribution A)

/-- Produce one label per reachable outcome. The default prints reduced fractions. -/
def labels (render : A → Rat → String := fun _ => toString) : List (A × String) :=
  d.rates.map fun (a,p) => (a,render a p)

theorem labels_nodup (render : A → Rat → String) :
    ((labels d render).map Prod.fst).Nodup := by
  simpa only [labels,List.map_map,Function.comp_def] using d.rates_nodup

theorem mem_labels_iff (render : A → Rat → String) (a : A) (s : String) :
    (a,s) ∈ labels d render ↔
      0 < d.probability (· == a) ∧ s = render a (d.probability (· == a)) := by
  constructor
  · intro mem
    obtain ⟨⟨x,p⟩,hit,eq⟩ := List.mem_map.mp mem
    cases eq
    obtain ⟨pos,rfl⟩ := (d.mem_rates_iff a p).mp hit
    exact ⟨pos,rfl⟩
  · rintro ⟨pos,rfl⟩
    exact List.mem_map.mpr ⟨(a,_),(d.mem_rates_iff a _).mpr ⟨pos,rfl⟩,rfl⟩

variable [Hashable A]

/-- Merge weights by outcome ID in a hash table before formatting. Labels follow
first occurrence order, even when the first row for an outcome has zero weight. -/
def labelsIndexed (render : A → Rat → String := fun _ => toString) : List (A × String) :=
  d.ratesIndexed.map fun (a,p) => (a,render a p)

@[simp] theorem labelsIndexed_eq (render : A → Rat → String) :
    labelsIndexed d render = labels d render := by
  rw [labelsIndexed, Distribution.ratesIndexed_eq, labels]

private def labelsAuto (render : A → Rat → String) :=
  let entries := Distribution.Internal.compactAdaptive d 8
  let rates := Distribution.Internal.ratesOfEntries entries
  rates.map fun (a,p) => (a,render a p)

private theorem labelsAuto_eq (render : A → Rat → String) :
    labelsAuto d render = labels d render := by
  unfold labelsAuto
  rw [Distribution.Internal.compactAdaptive_eq]
  rfl

/-- Check recorded labels by outcome ID in any display order. Compiled code starts with
a list merge. If more rows follow the ninth distinct ID, it transfers the accumulated
weights to a hash table. The first incorrect row takes precedence over missing labels.
Use `auditOrdered` to choose the first missing label in outcome order. -/
def audit (shown : List (A × String)) (render : A → Rat → String := fun _ => toString) :=
  TableAudit.diagnose (Std.HashMap.ofList (labels d render)) shown

private def auditAuto (shown : List (A × String)) (render : A → Rat → String) :=
  TableAudit.diagnose (Std.HashMap.ofList (labelsAuto d render)) shown

@[csimp] private theorem audit_eq : @audit = @auditAuto := by
  funext A dec d hash shown render
  rw [auditAuto,labelsAuto_eq,audit]

theorem audit_perm (shown : List (A × String)) (render : A → Rat → String) :
    audit d shown render = none ↔ shown.Perm (labels d render) :=
  TableAudit.diagnose_ofList_iff _ _ (labels_nodup d render)

/-- Accept any display order. Report the first incorrect displayed row. If all
displayed rows match, report the first missing outcome in `labels` order. -/
def auditOrdered (shown : List (A × String)) (render : A → Rat → String := fun _ => toString) :=
  TableAudit.diagnoseOrdered (labels d render) shown

private def auditOrderedAuto (shown : List (A × String)) (render : A → Rat → String) :=
  TableAudit.diagnoseOrdered (labelsAuto d render) shown

@[csimp] private theorem auditOrdered_eq : @auditOrdered = @auditOrderedAuto := by
  funext A dec d hash shown render
  rw [auditOrderedAuto,labelsAuto_eq,auditOrdered]

theorem auditOrdered_perm (shown : List (A × String)) (render : A → Rat → String) :
    auditOrdered d shown render = none ↔ shown.Perm (labels d render) :=
  TableAudit.diagnoseOrdered_iff _ _ (labels_nodup d render)

/-- A passing display lists each positive-probability outcome once with the
text produced by the supplied formatter. -/
theorem audit_iff (shown : List (A × String)) (render : A → Rat → String) :
    audit d shown render = none ↔
      (shown.map Prod.fst).Nodup ∧ ∀ a s, (a,s) ∈ shown ↔
        0 < d.probability (· == a) ∧ s = render a (d.probability (· == a)) := by
  rw [audit_perm]
  simp only [← mem_labels_iff]
  constructor
  · intro perm
    exact ⟨(perm.symm.map Prod.fst).nodup (labels_nodup d render),fun _ _ => perm.mem_iff⟩
  · rintro ⟨unique,mem⟩
    have nd (rows : List (A × String)) (ok : (rows.map Prod.fst).Nodup) : rows.Nodup := by
      rw [List.Nodup,List.pairwise_map] at ok
      exact ok.imp (by intro a b h eq; exact h (congrArg Prod.fst eq))
    exact (List.perm_ext_iff_of_nodup (nd _ unique) (nd _ (labels_nodup d render))).mpr
      fun (a,s) => mem a s

end Gamelib.ProbabilityText
