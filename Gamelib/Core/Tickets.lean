import Gamelib.Core.Scale

namespace Gamelib.Distribution

variable {A : Type}

private def lookupTicket (xs : List (A × Nat)) (t : Nat) : Option A :=
  if h : t < (xs.map Prod.snd).sum then some (select xs ⟨t,h⟩) else none

/-- Read a zero-based ticket from an external recording. -/
def draw? (d : Distribution A) (t : Nat) := lookupTicket d.entries t

theorem draw?_eq (d : Distribution A) (t : Nat) :
    d.draw? t = if h : t < (d.entries.map Prod.snd).sum then some (d.draw ⟨t,h⟩) else none := rfl

private theorem lookup_cons (a : A) (w t : Nat) (xs : List (A × Nat)) :
    lookupTicket ((a,w)::xs) t =
      if t < w then some a else lookupTicket xs (t-w) := by
  simp only [lookupTicket,List.map_cons,List.sum_cons,select]
  split <;> split <;> simp_all <;> omega

variable (event : A → Bool)

/-- Count matching tickets without expanding the weights. -/
def matchingTickets (d : Distribution A) (event : A → Bool) : Nat :=
  (d.entries.map fun x => if event x.1 then x.2 else 0).sum

theorem probability_eq_tickets (d : Distribution A) :
    d.probability event = (d.matchingTickets event : Rat) / ((d.entries.map Prod.snd).sum : Rat) := by
  unfold probability expectation matchingTickets
  dsimp only
  apply congrArg (fun n : Rat => n / ((d.entries.map Prod.snd).sum : Rat))
  generalize d.entries = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]
    by_cases h : event x.1 <;> simp [h] at ih ⊢ <;> simp [ih]

private def before : List (A × Nat) → Nat → Nat
  | [], _ => 0
  | (a,w)::xs, t =>
    (if event a then min t w else 0) + before xs (t-w)

/-- Number of matching tickets strictly below the supplied ticket. -/
def ticketsBefore (d : Distribution A) (event : A → Bool) (t : Nat) :=
  before event d.entries t

private def locate (offset rank : Nat) : List (A × Nat) → Option Nat
  | [] => none
  | (a,w)::xs =>
    let count := if event a then w else 0
    if rank < count then some (offset + rank)
    else locate (offset+w) (rank-count) xs

/-- Return the original ticket for the zero-based rank among matching draws.
The default rank selects the first matching ticket. -/
def ticketFor (d : Distribution A) (event : A → Bool) (rank : Nat := 0) :=
  locate event 0 rank d.entries

private theorem locate_some (xs : List (A × Nat)) (offset rank : Nat) :
    (locate event offset rank xs).isSome ↔
      rank < (xs.map fun x => if event x.1 then x.2 else 0).sum := by
  induction xs generalizing offset rank with
  | nil => simp [locate]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    simp only [locate,List.map_cons,List.sum_cons]
    by_cases ok : event a
    · simp only [ok,↓reduceIte]
      split
      · simp; omega
      · rw [ih]; omega
    · simp [ok,ih]

theorem ticketFor_isSome (d : Distribution A) (rank : Nat) :
    (d.ticketFor event rank).isSome ↔ rank < d.matchingTickets event :=
  locate_some event _ _ _

private theorem before_zero (xs : List (A × Nat)) : before event xs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [before,ih]

private theorem locate_ge (xs : List (A × Nat)) (offset rank t : Nat)
    (h : locate event offset rank xs = some t) : offset ≤ t := by
  induction xs generalizing offset rank with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    simp only [locate] at h
    by_cases ok : event a
    · simp only [ok,↓reduceIte] at h
      split at h
      · cases h; omega
      · exact Nat.le_trans (Nat.le_add_right _ _) (ih _ _ h)
    · simp [ok] at h
      exact Nat.le_trans (Nat.le_add_right _ _) (ih _ _ h)

private theorem locate_iff (xs : List (A × Nat)) (offset rank t : Nat) :
    locate event offset rank xs = some (offset+t) ↔
      (lookupTicket xs t).any event ∧ before event xs t = rank := by
  induction xs generalizing offset rank t with
  | nil => simp [locate,lookupTicket]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    simp only [lookup_cons,locate,before]
    by_cases small : t < w
    · simp only [ite_eq_left small,Nat.sub_eq_zero_of_le (Nat.le_of_lt small),before_zero,
        Nat.min_eq_left (Nat.le_of_lt small),Option.any_some,Nat.add_zero]
      by_cases ok : event a
      · simp only [ok,↓reduceIte,true_and]
        split
        · simp [eq_comm]
        · constructor
          · intro h
            have := locate_ge event _ _ _ _ h
            omega
          · omega
      · simp [ok]
        intro h
        have := locate_ge event _ _ _ _ h
        omega
    · have shift : offset+t = offset+w+(t-w) := by omega
      simp only [ite_eq_right small,Nat.min_eq_right (Nat.le_of_not_gt small)]
      by_cases ok : event a
      · simp only [ok,↓reduceIte]
        split
        · simp only [Option.some.injEq]
          omega
        · rw [shift,ih]
          exact and_congr_right' (by omega)
      · simp [ok,shift,ih]

theorem ticketFor_iff (d : Distribution A) (rank t : Nat) :
    d.ticketFor event rank = some t ↔
      (d.draw? t).any event ∧ d.ticketsBefore event t = rank := by
  simpa only [Nat.zero_add,ticketFor,draw?,ticketsBefore] using locate_iff event d.entries 0 rank t

theorem probability_pos_iff_ticketFor (d : Distribution A) :
    0 < d.probability event ↔ (d.ticketFor event 0).isSome := by
  rw [ticketFor_isSome,probability_eq_tickets,Rat.lt_div_iff (Rat.natCast_pos.mpr d.positive),
    Rat.zero_mul,Rat.natCast_pos]

theorem probability_pos_iff_draw (d : Distribution A) :
    0 < d.probability event ↔ ∃ t, (d.draw? t).any event := by
  rw [probability_pos_iff_ticketFor]
  constructor
  · intro h
    obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp h
    exact ⟨t,((ticketFor_iff event d 0 t).mp found).1⟩
  · rintro ⟨t,ok⟩
    have found := (ticketFor_iff event d (d.ticketsBefore event t) t).mpr ⟨ok,rfl⟩
    have lt := (ticketFor_isSome event d _).mp (Option.isSome_iff_exists.mpr ⟨t,found⟩)
    rw [ticketFor_isSome]
    omega

private theorem locate_filter (xs : List (A × Nat)) (offset rank : Nat) :
    (locate event offset rank xs).bind (fun t => lookupTicket xs (t-offset)) =
      lookupTicket (xs.filter fun x => event x.1) rank := by
  induction xs generalizing offset rank with
  | nil => simp [locate,lookupTicket]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    have skip (r : Nat) :
        (locate event (offset+w) r xs).bind (fun t => lookupTicket ((a,w)::xs) (t-offset)) =
          lookupTicket (xs.filter fun x => event x.1) r := by
      rw [← ih (offset+w) r]
      cases h : locate event (offset+w) r xs with
      | none => rfl
      | some t =>
        have bound := locate_ge event _ _ _ _ h
        simp only [Option.bind_some,lookup_cons]
        rw [ite_eq_right (by omega : ¬ t-offset < w),Nat.sub_sub]
    by_cases ok : event a
    · simp only [locate,List.filter_cons,ok,↓reduceIte]
      rw [lookup_cons]
      split
      · rename_i lt; simp [lookup_cons,lt]
      · exact skip _
    · simpa [locate,ok] using skip rank

/-- A rank in the filtered table selects the same outcome as its ticket
in the original table, including when the rank is out of range. -/
theorem draw?_filter (d filtered : Distribution A)
    (entries : filtered.entries = d.entries.filter fun x => event x.1) (rank : Nat) :
    filtered.draw? rank = (d.ticketFor event rank).bind d.draw? := by
  unfold draw? ticketFor
  rw [entries]
  simpa only [Nat.sub_zero] using (locate_filter event d.entries 0 rank).symm

/-- Event inclusion on the table suffices for a probability comparison. -/
theorem probability_mono (d : Distribution A) {p q : A → Bool}
    (implies : ∀ x ∈ d.entries, p x.1 → q x.1) : d.probability p ≤ d.probability q := by
  rw [probability_eq_tickets,probability_eq_tickets]
  have pos := Rat.natCast_pos.mpr d.positive
  apply Rat.not_lt.mp
  rw [Rat.div_lt_iff pos,Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.natCast_lt_natCast]
  apply Nat.not_lt.mpr
  unfold matchingTickets
  generalize d.entries = xs at implies ⊢
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ (ih fun a ha => implies a (by simp [ha]))
    by_cases h : p x.1
    · simp [h,implies x (by simp) h]
    · simp [h]

end Gamelib.Distribution
