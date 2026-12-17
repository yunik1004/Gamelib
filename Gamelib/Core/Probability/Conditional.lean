import Gamelib.Core.Probability.Expectation
import Gamelib.Core.Tickets.Rank

/-! Filter weighted rows, recover original tickets and apply Bayes’ rule. -/

namespace Gamelib.Distribution

variable {A : Type}

private theorem filter_mass (event : A → Bool) (d : Distribution A) :
    ((d.entries.filter fun x => event x.1).map Prod.snd).sum = d.matchingTickets event := by
  unfold matchingTickets countTickets
  generalize d.entries = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases ok : event x.1 <;> simp [ok,ih]

theorem given_isSome (d : Distribution A) (event : A → Bool) :
    (d.given event).isSome ↔ 0 < d.probability event := by
  rw [probability_pos_iff_ticketFor,ticketFor_isSome,← filter_mass]
  unfold given
  dsimp only
  split <;> simp_all

theorem draw?_given {d selected : Distribution A} {event : A → Bool}
    (ok : d.given event = some selected) (rank : Nat) :
    selected.draw? rank = (d.ticketFor event rank).bind d.draw? :=
  draw?_filter event d selected (given_entries ok) rank

private theorem weighted_filter (event : A → Bool) (score : A → Rat) (xs : List (A × Nat)) :
    weightedSum (xs.filter fun x => event x.1) score =
      weightedSum xs (fun a => if event a then score a else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    by_cases ok : event a <;> simp [ok,weightedSum_cons,ih,Rat.zero_add]

theorem expectation_given {d selected : Distribution A} {event : A → Bool}
    (ok : d.given event = some selected) (score : A → Rat) :
    selected.expectation score =
      (d.expectation fun a => if event a then score a else 0) / d.probability event := by
  have pos := (given_isSome d event).mp (by simp [ok])
  have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive)
  rw [← Rat.mul_div_cancel (a := selected.expectation score) (Rat.ne_of_gt pos)]
  congr 1
  rw [← Rat.mul_div_cancel (a := selected.expectation score * d.probability event) nz]
  change _ = weightedSum d.entries (fun a => if event a then score a else 0) / ((d.entries.map Prod.snd).sum : Rat)
  congr 1
  rw [Rat.mul_assoc,probability_eq_tickets,Rat.div_mul_cancel nz]
  have total : d.matchingTickets event = (selected.entries.map Prod.snd).sum := by
    rw [given_entries ok,filter_mass]
  rw [total,expectation_total,given_entries ok,weighted_filter]

theorem probability_given {d selected : Distribution A} {event : A → Bool}
    (ok : d.given event = some selected) (test : A → Bool) :
    selected.probability test =
      (d.probability fun a => event a && test a) / d.probability event := by
  unfold probability
  rw [expectation_given ok]
  congr 2
  funext a
  by_cases h : event a <;> simp [h]

/-- A conditional mean exists exactly when the conditioning event has positive weight. -/
theorem expectationGiven_eq (d : Distribution A) (event : A → Bool) (score : A → Rat) :
    d.expectationGiven? event score = if 0 < d.probability event then
      some ((d.expectation fun a => if event a then score a else 0) / d.probability event)
    else none := by
  simp only [expectationGiven?,← given_isSome]
  cases h : d.given event with
  | none => rfl
  | some sub => exact congrArg some (expectation_given h score)

/-- A zero conditional probability differs from an impossible condition. -/
theorem probabilityGiven_eq (d : Distribution A) (event test : A → Bool) :
    d.probabilityGiven? event test = if 0 < d.probability event then
      some ((d.probability fun a => event a && test a) / d.probability event)
    else none := by
  simp only [probabilityGiven?,← given_isSome]
  cases h : d.given event with
  | none => rfl
  | some sub => exact congrArg some (probability_given h test)

/-- Reverse the conditioning event using its probability in the original table. -/
theorem bayes {d left right : Distribution A} {p q : A → Bool}
    (hp : d.given p = some left) (hq : d.given q = some right) :
    left.probability q = right.probability p * d.probability q / d.probability p := by
  have pos := (given_isSome d q).mp (by simp [hq])
  rw [probability_given hp,probability_given hq,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  congr 2
  funext a
  exact Bool.and_comm _ _

/-- Applying two filters preserves the row order of their intersection. -/
theorem given_given (d : Distribution A) (p q : A → Bool) :
    (d.given p).bind (fun sub => sub.given q) = d.given (fun a => p a && q a) := by
  cases h : d.given p with
  | some sub =>
    rw [Option.bind_some]
    unfold given
    simp only [given_entries h,List.filter_filter,Bool.and_comm]
  | none =>
    have no : ¬ (d.given p).isSome := by simp [h]
    rw [given_isSome,probability_pos_iff_draw] at no
    cases h' : d.given (fun a => p a && q a) with
    | none => rfl
    | some sub =>
      have pos := (given_isSome d (fun a => p a && q a)).mp (by simp [h'])
      obtain ⟨t,both⟩ := (probability_pos_iff_draw _ d).mp pos
      apply False.elim
      apply no
      exact ⟨t,by cases ht : d.draw? t <;> simp_all⟩

end Gamelib.Distribution
