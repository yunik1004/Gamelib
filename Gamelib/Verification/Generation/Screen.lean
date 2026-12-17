import Gamelib.Core.Distribution
import Gamelib.Core.Foundation.Checks

/-! Evaluate generator checks once and retain the positive-weight rows for later queries. -/

namespace Gamelib

/-- A checked table in input order. Repeated rows remain separate. -/
structure GeneratorScreen (A : Type) where
  private mk ::
  rejected : List (A × List String)
  accepted : Option (Distribution A)
  acceptance : Rat

namespace Distribution
variable {A : Type} (d : Distribution A) (rules : List (Check A))

/-- Keep every passing row, including zero-weight rows, when some passing weight exists. -/
def passing := d.given (Check.passes rules)

theorem passing_sound (valid : Distribution A)
    (h : d.passing rules = some valid) (a : A) (w : Nat) (member : (a,w) ∈ valid.entries) :
    ∀ r ∈ rules, r.test a = true := by
  rw [given_entries (show d.given (Check.passes rules) = some valid from h)] at member
  exact (Check.passes_iff rules a).mp (List.mem_filter.mp member).2

private def checked (xs : List (A × Nat)) :=
  xs.filterMap fun (a,w) =>
    if w == 0 then none else some (a,w,Check.failures rules a)

private def acceptedRows (rows : List (A × Nat × List String)) :=
  rows.filterMap fun (a,w,errors) =>
    if errors.isEmpty then some (a,w) else none

/-- Skip zero weights before running checks. Keep all rejection messages in rule order. -/
def screen : GeneratorScreen A :=
  let rows := checked rules d.entries
  let rejected := rows.filterMap fun (a,_,errors) =>
    if errors.isEmpty then none else some (a,errors)
  let accepted := acceptedRows rows
  let hits := totalWeight accepted
  let total := totalWeight d.entries
  ⟨rejected,if h : 0 < hits then some ⟨accepted,h⟩ else none,(hits : Rat) / (total : Rat)⟩

private theorem acceptedRows_eq (xs : List (A × Nat)) :
    acceptedRows (checked rules xs) =
      xs.filter (fun p => 0 < p.2 && Check.passes rules p.1) := by
  simp only [acceptedRows,checked,List.filterMap_filterMap]
  rw [← List.filterMap_eq_filter]
  congr 1
  funext p
  obtain ⟨a,_ | w⟩ := p <;> simp [Check.passes_eq_isEmpty,Option.guard]

private theorem hits_eq (xs : List (A × Nat)) :
    ((acceptedRows (checked rules xs)).map Prod.snd).sum = countTickets xs (Check.passes rules) := by
  rw [acceptedRows_eq]
  unfold countTickets
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,_ | w⟩ := p <;> cases h : Check.passes rules a <;> simp [h,ih]

theorem screen_acceptance :
    (d.screen rules).acceptance = d.probability (Check.passes rules) := by
  rw [probability_eq_tickets,matchingTickets,← hits_eq]
  rfl

theorem screen_accepted :
    (d.screen rules).accepted =
      let xs := d.entries.filter (fun p => 0 < p.2 && Check.passes rules p.1)
      if h : 0 < (xs.map Prod.snd).sum then some ⟨xs,h⟩ else none := by
  rw [← acceptedRows_eq]
  rfl

theorem screen_rejected :
    (d.screen rules).rejected = d.entries.filterMap fun (a,w) =>
      if w == 0 || Check.passes rules a then none else some (a,Check.failures rules a) := by
  simp only [screen,checked,List.filterMap_filterMap]
  congr 1
  funext p
  obtain ⟨a,_ | w⟩ := p <;> simp [Check.passes_eq_isEmpty]

/-- Dropping impossible rows changes neither the existence nor the value of a conditional mean. -/
theorem screen_expectation (score : A → Rat) :
    (d.screen rules).accepted.map (·.expectation score) =
      d.expectationGiven? (Check.passes rules) score := by
  rw [screen_accepted,expectationGiven?,given]
  let keep := fun p : A × Nat => Check.passes rules p.1
  have sums {V : Type} [Add V] [Zero V] (add : ∀ v : V, 0 + v = v)
      (f : A × Nat → V) (zero : ∀ a, f (a,0) = 0) (xs : List (A × Nat)) :
      ((xs.filter fun p => 0 < p.2 && keep p).map f).sum =
      ((xs.filter keep).map f).sum := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      obtain ⟨a,_ | w⟩ := p <;> cases h : Check.passes rules a <;>
        simp [keep,h,zero,add] at ih ⊢ <;> rw [ih]
  have total := sums Nat.zero_add Prod.snd (fun _ => rfl) d.entries
  unfold keep at total
  dsimp only
  split <;> split
  · simp only [Option.map_some,expectation]
    rw [total,sums Rat.zero_add _ (by simp [Rat.mul_zero])]
  · omega
  · omega
  · rfl

theorem screen_accepted_isSome :
    (d.screen rules).accepted.isSome = (d.passing rules).isSome := by
  have h := congrArg Option.isSome (d.screen_expectation rules (fun _ => 0))
  simpa only [passing,expectationGiven?,Option.isSome_map] using h

end Distribution
end Gamelib
