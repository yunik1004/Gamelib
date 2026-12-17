import Gamelib.Core.Distribution

/-! Count event tickets and bound exact probabilities without enumerating draws. -/

namespace Gamelib.Distribution

variable {A : Type}

theorem countTickets_add_complement (xs : List (A × Nat)) (event : A → Bool) :
    countTickets xs event + countTickets xs (fun a => !event a) = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [countTickets,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : event x.1 <;> simp [h] at ih ⊢ <;> omega

variable (event : A → Bool)

theorem matchingTickets_add_complement (d : Distribution A) (event : A → Bool) :
    d.matchingTickets event + d.matchingTickets (fun a => !event a) = (d.entries.map Prod.snd).sum :=
  countTickets_add_complement d.entries event

theorem countTickets_eq_zero_iff (xs : List (A × Nat)) (event : A → Bool) :
    countTickets xs event = 0 ↔ ∀ e ∈ xs, 0 < e.2 → event e.1 = false := by
  induction xs with
  | nil => simp [countTickets]
  | cons x xs ih =>
    change (if event x.1 then x.2 else 0) + countTickets xs event = 0 ↔ _
    rw [Nat.add_eq_zero_iff,ih,List.forall_mem_cons]
    cases h : event x.1 <;> simp

theorem probability_add_complement (d : Distribution A) (event : A → Bool) :
    d.probability event + d.probability (fun a => !event a) = 1 := by
  rw [probability_eq_tickets,probability_eq_tickets,Rat.div_def,Rat.div_def,
    ← Rat.add_mul,← Rat.natCast_add,matchingTickets_add_complement,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive))]

/-- Complement first, for expressions that put the failure probability on the left. -/
theorem probability_compl (d : Distribution A) (event : A → Bool) :
    d.probability (fun a => !event a) + d.probability event = 1 := by
  rw [Rat.add_comm,probability_add_complement]

/-- An event is impossible exactly when it fails on every positive-weight row. -/
theorem probability_eq_zero_iff (d : Distribution A) (event : A → Bool) :
    d.probability event = 0 ↔ ∀ e ∈ d.entries, 0 < e.2 → event e.1 = false := by
  rw [probability_eq_tickets,← countTickets_eq_zero_iff,← matchingTickets,← Rat.natCast_eq_zero_iff]
  constructor
  · intro h
    rw [← Rat.div_mul_cancel (a := (d.matchingTickets event : Rat))
      (Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive)),h,Rat.zero_mul]
  · intro h
    rw [h,Rat.div_def,Rat.zero_mul]

/-- Zero-weight rows cannot invalidate a guarantee. -/
theorem probability_eq_one_iff (d : Distribution A) (event : A → Bool) :
    d.probability event = 1 ↔ ∀ e ∈ d.entries, 0 < e.2 → event e.1 := by
  have cancel (a b : Rat) : a = a + b ↔ b = 0 :=
    ⟨fun h => Rat.add_left_cancel a (h.symm.trans (Rat.add_zero a).symm),
     fun h => by rw [h,Rat.add_zero]⟩
  rw [← d.probability_add_complement event,cancel,probability_eq_zero_iff]
  simp

/-- An event that holds on every listed outcome has probability one. -/
theorem probability_eq_one_of_all (d : Distribution A) (event : A → Bool)
    (all : ∀ t ∈ d.entries.map Prod.fst, event t) : d.probability event = 1 :=
  (d.probability_eq_one_iff event).mpr fun x hx _ => all x.1 (List.mem_map_of_mem hx)

/-- Event inclusion on the table suffices for a probability comparison. -/
theorem probability_mono (d : Distribution A) {p q : A → Bool}
    (implies : ∀ x ∈ d.entries, p x.1 → q x.1) : d.probability p ≤ d.probability q := by
  rw [probability_eq_tickets,probability_eq_tickets]
  have pos := Rat.natCast_pos.mpr d.positive
  apply Rat.not_lt.mp
  rw [Rat.div_lt_iff pos,Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.natCast_lt_natCast]
  apply Nat.not_lt.mpr
  unfold matchingTickets countTickets
  generalize d.entries = xs at implies ⊢
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ (ih fun a ha => implies a (by simp [ha]))
    by_cases h : p x.1
    · simp [h,implies x (by simp) h]
    · simp [h]

theorem probability_bounds (d : Distribution A) :
    0 ≤ d.probability event ∧ d.probability event ≤ 1 := by
  have pos := Rat.natCast_pos.mpr d.positive
  rw [probability_eq_tickets]
  constructor
  · apply Rat.not_lt.mp
    rw [Rat.div_lt_iff pos,Rat.zero_mul]
    exact Rat.not_lt.mpr Rat.natCast_nonneg
  · apply Rat.not_lt.mp
    rw [Rat.lt_div_iff pos,Rat.one_mul,Rat.natCast_lt_natCast]
    apply Nat.not_lt.mpr
    exact Nat.le.intro (d.matchingTickets_add_complement event)

/-- Reducing the event fraction can only decrease its denominator. -/
theorem probability_den_le (d : Distribution A) :
    (d.probability event).den ≤ (d.entries.map Prod.snd).sum := by
  rw [probability_eq_tickets,← Rat.intCast_natCast (d.matchingTickets event),
    ← Rat.mkRat_eq_div,Rat.den_mkRat,ite_eq_right (Nat.ne_of_gt d.positive)]
  exact Nat.div_le_self _ _

end Gamelib.Distribution
