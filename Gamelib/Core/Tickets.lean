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

private def starts (offset : Nat) : List (A × Nat) → List (Nat × A)
  | [] => []
  | (a,w)::xs =>
    let rest := starts (offset+w) xs
    if w = 0 then rest else (offset,a)::rest

/-- First ticket of each positive-weight row, in original draw order. -/
def ticketStarts (d : Distribution A) := starts 0 d.entries

private theorem starts_sound (xs : List (A × Nat)) (offset t : Nat) (a : A)
    (hit : (t,a) ∈ starts offset xs) :
    offset ≤ t ∧ lookupTicket xs (t-offset) = some a := by
  induction xs generalizing offset with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨b,w⟩ := x
    rw [starts] at hit
    rw [lookup_cons]
    by_cases zero : w = 0
    · subst w
      simpa using ih offset (by simpa using hit)
    rw [ite_eq_right zero,List.mem_cons] at hit
    rcases hit with eq | tail
    · cases eq
      simp [Nat.pos_of_ne_zero zero]
    · obtain ⟨le,ok⟩ := ih _ tail
      rw [ite_eq_right (by omega),Nat.sub_sub]
      exact ⟨by omega,ok⟩

theorem ticketStarts_sound (d : Distribution A) {t : Nat} {a : A}
    (hit : (t,a) ∈ d.ticketStarts) : d.draw? t = some a :=
  (starts_sound d.entries 0 t a hit).2

private theorem starts_cover (xs : List (A × Nat)) (offset t : Nat) (a : A)
    (hit : lookupTicket xs t = some a) : ∃ i, (i,a) ∈ starts offset xs := by
  induction xs generalizing offset t with
  | nil => simp [lookupTicket] at hit
  | cons x xs ih =>
    obtain ⟨b,w⟩ := x
    rw [lookup_cons] at hit
    rw [starts]
    split at hit
    · cases hit
      exact ⟨offset,by rw [ite_eq_right (by omega)]; simp⟩
    · obtain ⟨i,mem⟩ := ih (offset+w) _ hit
      exact ⟨i,by split <;> simp [mem]⟩

theorem ticketStarts_cover (d : Distribution A) {t : Nat} {a : A}
    (hit : d.draw? t = some a) : ∃ i, (i,a) ∈ d.ticketStarts :=
  starts_cover d.entries 0 t a hit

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

private theorem before_succ (xs : List (A × Nat)) (t : Nat) :
    before event xs (t+1) = before event xs t +
      if (lookupTicket xs t).any event then 1 else 0 := by
  induction xs generalizing t with
  | nil => simp [before,lookupTicket]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    rw [before,before,lookup_cons]
    by_cases lt : t < w
    · rw [ite_eq_left lt,Nat.sub_eq_zero_of_le lt,Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)]
      by_cases hit : event a <;> simp [hit,before_zero] <;> omega
    · rw [ite_eq_right lt,show t+1-w = t-w+1 by omega,ih]
      simp [Nat.min_eq_right (show w ≤ t+1 by omega),Nat.min_eq_right (show w ≤ t by omega),
        Nat.add_assoc]

theorem ticketsBefore_succ (d : Distribution A) (t : Nat) :
    d.ticketsBefore event (t+1) = d.ticketsBefore event t +
      if (d.draw? t).any event then 1 else 0 :=
  before_succ event _ _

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
    unfold matchingTickets
    generalize d.entries = xs
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (by split <;> omega) ih

/-- Reducing the event fraction can only decrease its denominator. -/
theorem probability_den_le (d : Distribution A) :
    (d.probability event).den ≤ (d.entries.map Prod.snd).sum := by
  rw [probability_eq_tickets,← Rat.intCast_natCast (d.matchingTickets event),
    ← Rat.mkRat_eq_div,Rat.den_mkRat,ite_eq_right (Nat.ne_of_gt d.positive)]
  exact Nat.div_le_self _ _

section Compare
variable {B : Type} (test : Option A → Option B → Bool)

/-- Advance to the next boundary in either table. Every step consumes at
least one row, including when that row has zero weight. -/
private def scanPairs (xs : List (A × Nat)) (ys : List (B × Nat)) (base : Nat) : Option Nat :=
  match xs,ys with
  | [],[] => if test none none then some base else none
  | (a,w) :: as',[] =>
    if 0 < w ∧ test (some a) none then some base
    else scanPairs as' [] (base+w)
  | [],(b,v) :: bs =>
    if 0 < v ∧ test none (some b) then some base
    else scanPairs [] bs (base+v)
  | (a,w) :: as',(b,v) :: bs =>
    if 0 < w ∧ 0 < v ∧ test (some a) (some b) then some base
    else if w ≤ v then scanPairs as' ((b,v-w)::bs) (base+w)
    else scanPairs ((a,w-v)::as') bs (base+v)
termination_by xs.length + ys.length
decreasing_by all_goals simp; all_goals omega

private def Earliest (p : Nat → Bool) (base : Nat) : Option Nat → Prop
  | none => ∀ i, ¬ p i
  | some n => ∃ i, n = base+i ∧ p i ∧ ∀ j < i, ¬ p j

private theorem Earliest.here {p : Nat → Bool} {base : Nat} (hit : p 0) :
    Earliest p base (some base) :=
  ⟨0,rfl,hit,by simp⟩

private theorem Earliest.skip {p q : Nat → Bool} {base width : Nat} {r : Option Nat}
    (tail : Earliest q (base+width) r) (empty : ∀ i < width, ¬ p i)
    (shift : ∀ i, p (width+i) = q i) : Earliest p base r := by
  have miss (i : Nat) (h : width ≤ i) : p i = q (i-width) := by
    simpa [Nat.add_sub_of_le h] using shift (i-width)
  cases r with
  | none =>
    intro i
    by_cases lt : i < width
    · exact empty i lt
    rw [miss i (by omega)]
    exact tail _
  | some n =>
    obtain ⟨i,eq,hit,prior⟩ := tail
    refine ⟨width+i,by omega,by rw [shift]; exact hit,?_⟩
    intro j lt
    by_cases small : j < width
    · exact empty j small
    rw [miss j (by omega)]
    exact prior _ (by omega)

private theorem lookup_nil (t : Nat) : lookupTicket ([] : List (A × Nat)) t = none := by
  simp [lookupTicket]

private theorem scanPairs_spec (xs : List (A × Nat)) (ys : List (B × Nat)) (base : Nat) :
    Earliest (fun i => test (lookupTicket xs i) (lookupTicket ys i)) base
      (scanPairs test xs ys base) := by
  induction xs,ys,base using scanPairs.induct test <;> rw [scanPairs]
  case case1 h =>
    rw [ite_eq_left h]
    exact Earliest.here (by simpa only [lookup_nil])
  case case2 h =>
    rw [ite_eq_right h]
    intro i
    simpa only [lookup_nil]
  case case3 h =>
    rw [ite_eq_left h]
    apply Earliest.here
    simp [lookup_nil,lookup_cons,h.1,h.2]
  case case4 no ih =>
    rw [ite_eq_right no]
    apply Earliest.skip ih
    · intro i lt
      simp only [lookup_nil,lookup_cons,ite_eq_left lt]
      exact fun hit => no ⟨by omega,hit⟩
    · intro i
      simp [lookup_nil,lookup_cons,Nat.not_lt_of_le (Nat.le_add_right _ _)]
  case case5 h =>
    rw [ite_eq_left h]
    apply Earliest.here
    simp [lookup_nil,lookup_cons,h.1,h.2]
  case case6 no ih =>
    rw [ite_eq_right no]
    apply Earliest.skip ih
    · intro i lt
      simp only [lookup_nil,lookup_cons,ite_eq_left lt]
      exact fun hit => no ⟨by omega,hit⟩
    · intro i
      simp [lookup_nil,lookup_cons,Nat.not_lt_of_le (Nat.le_add_right _ _)]
  case case7 h =>
    rw [ite_eq_left h]
    apply Earliest.here
    simp [lookup_cons,h.1,h.2.1,h.2.2]
  case case8 no le ih =>
    rw [ite_eq_right no,ite_eq_left le]
    apply Earliest.skip ih
    · intro i lt
      simp only [lookup_cons,ite_eq_left lt,ite_eq_left (Nat.lt_of_lt_of_le lt le)]
      exact fun hit => no ⟨by omega,by omega,hit⟩
    · intro i
      simp [lookup_cons,Nat.not_lt_of_le (Nat.le_add_right _ _)]
      split <;> split <;> grind
  case case9 no gt ih =>
    rw [ite_eq_right no,ite_eq_right gt]
    apply Earliest.skip ih
    · intro i lt
      simp only [lookup_cons,ite_eq_left lt,ite_eq_left (Nat.lt_trans lt (Nat.lt_of_not_le gt))]
      exact fun hit => no ⟨by omega,by omega,hit⟩
    · intro i
      simp [lookup_cons,Nat.not_lt_of_le (Nat.le_add_right _ _)]
      split <;> split <;> grind

variable (old : Distribution A) (new : Distribution B)

/-- Find the least ticket satisfying a comparison of the two draws.
Each missing draw is `none`, including beyond both tables. -/
def firstTicketWhere (old : Distribution A) (new : Distribution B)
    (p : Option A → Option B → Bool) : Option Nat :=
  scanPairs p old.entries new.entries 0

theorem firstTicketWhere_eq_none (p : Option A → Option B → Bool) :
    old.firstTicketWhere new p = none ↔ ∀ i, ¬ p (old.draw? i) (new.draw? i) := by
  have h : Earliest (fun i => p (old.draw? i) (new.draw? i)) 0 (old.firstTicketWhere new p) :=
    scanPairs_spec p _ _ _
  generalize old.firstTicketWhere new p = result at *
  cases result with
  | none => exact iff_of_true rfl h
  | some n =>
    obtain ⟨i,_,hit,_⟩ := h
    exact iff_of_false (by simp) fun all => all i hit

theorem firstTicketWhere_eq_some (p : Option A → Option B → Bool) (i : Nat) :
    old.firstTicketWhere new p = some i ↔
      p (old.draw? i) (new.draw? i) ∧ ∀ j < i, ¬ p (old.draw? j) (new.draw? j) := by
  have h : Earliest (fun i => p (old.draw? i) (new.draw? i)) 0 (old.firstTicketWhere new p) :=
    scanPairs_spec p _ _ _
  generalize old.firstTicketWhere new p = result at *
  cases result with
  | none => exact iff_of_false (by simp) fun ok => h i ok.1
  | some n =>
    obtain ⟨k,eq,hit,prior⟩ := h
    rw [Nat.zero_add] at eq
    subst n
    constructor
    · intro e
      cases e
      exact ⟨hit,prior⟩
    · rintro ⟨yes,earlier⟩
      exact congrArg some (Nat.le_antisymm (Nat.le_of_not_gt fun lt => prior i lt yes)
        (Nat.le_of_not_gt fun lt => earlier k lt hit))

end Compare

variable [DecidableEq A] (old new : Distribution A)

/-- Detect changed, removed or newly valid tickets. -/
def firstTicketChange : Option Nat := old.firstTicketWhere new (· != ·)

theorem firstTicketChange_eq_none :
    old.firstTicketChange new = none ↔ ∀ i, old.draw? i = new.draw? i := by
  simp [firstTicketChange,firstTicketWhere_eq_none]

theorem firstTicketChange_eq_some (i : Nat) :
    old.firstTicketChange new = some i ↔
      old.draw? i ≠ new.draw? i ∧ ∀ j < i, old.draw? j = new.draw? j := by
  simp [firstTicketChange,firstTicketWhere_eq_some]

/-- Only check tickets that could appear in a recording from the original table. -/
def firstReplayFailure : Option Nat :=
  old.firstTicketWhere new fun x y => x.isSome && x != y

theorem firstReplayFailure_eq_none :
    old.firstReplayFailure new = none ↔ ∀ i a, old.draw? i = some a → new.draw? i = some a := by
  rw [firstReplayFailure,firstTicketWhere_eq_none]
  simp only [Bool.and_eq_true,Option.isSome_iff_exists,bne_iff_ne]
  grind

theorem firstReplayFailure_eq_some (i : Nat) :
    old.firstReplayFailure new = some i ↔
      (∃ a, old.draw? i = some a ∧ new.draw? i ≠ some a) ∧
      ∀ j < i, ∀ a, old.draw? j = some a → new.draw? j = some a := by
  rw [firstReplayFailure,firstTicketWhere_eq_some]
  simp only [Bool.and_eq_true,Option.isSome_iff_exists,bne_iff_ne]
  grind

omit [DecidableEq A] in
theorem ticketsBefore_eq_of_prefix (t : Nat) (same : ∀ i < t, old.draw? i = new.draw? i) :
    old.ticketsBefore event t = new.ticketsBefore event t := by
  induction t with
  | zero => simp [ticketsBefore,before_zero]
  | succ t ih =>
    rw [ticketsBefore_succ,ticketsBefore_succ,same t (by omega),ih (fun i h => same i (by omega))]

/-- Preserving every old ticket preserves its rank among matches for any event. -/
theorem ticketFor_of_replay (safe : old.firstReplayFailure new = none) {rank t : Nat}
    (hit : old.ticketFor event rank = some t) : new.ticketFor event rank = some t := by
  obtain ⟨ok,eq⟩ := (old.ticketFor_iff event rank t).mp hit
  obtain ⟨a,draw,yes⟩ := (Option.any_eq_true _ _).mp ok
  have valid : t < (old.entries.map Prod.snd).sum := by
    rw [draw?_eq] at draw
    split at draw <;> first | assumption | contradiction
  have replay := (old.firstReplayFailure_eq_none new).mp safe
  refine (new.ticketFor_iff event rank t).mpr ⟨by simp [replay t a draw,yes],?_⟩
  rw [← old.ticketsBefore_eq_of_prefix event new t _]
  · exact eq
  · intro i lt
    have prior := Nat.lt_trans lt valid
    have row : old.draw? i = some (old.draw ⟨i,prior⟩) := by rw [draw?_eq,dite_eq_left prior]
    exact row.trans (replay i _ row).symm

theorem matchingTickets_le_of_replay (safe : old.firstReplayFailure new = none) :
    old.matchingTickets event ≤ new.matchingTickets event := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp
    ((old.ticketFor_isSome event _).mpr lt)
  have same := old.ticketFor_of_replay event new safe hit
  exact Nat.lt_irrefl _ ((new.ticketFor_isSome event _).mp (Option.isSome_iff_exists.mpr ⟨t,same⟩))

theorem total_le_of_replay (safe : old.firstReplayFailure new = none) :
    (old.entries.map Prod.snd).sum ≤ (new.entries.map Prod.snd).sum := by
  simpa [matchingTickets] using old.matchingTickets_le_of_replay (fun _ => true) new safe

theorem replay_of_no_change (same : old.firstTicketChange new = none) :
    old.firstReplayFailure new = none := by
  rw [firstReplayFailure_eq_none]
  intro i a h
  rw [← (old.firstTicketChange_eq_none new).mp same i,h]

theorem total_eq_of_no_change (same : old.firstTicketChange new = none) :
    (old.entries.map Prod.snd).sum = (new.entries.map Prod.snd).sum := by
  have back := (new.firstTicketChange_eq_none old).mpr
    fun i => ((old.firstTicketChange_eq_none new).mp same i).symm
  exact Nat.le_antisymm (old.total_le_of_replay new (old.replay_of_no_change new same))
    (new.total_le_of_replay old (new.replay_of_no_change old back))

end Gamelib.Distribution
