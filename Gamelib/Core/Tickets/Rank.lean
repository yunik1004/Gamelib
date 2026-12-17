import Gamelib.Core.Tickets.Count

/-! Read recorded tickets and convert between event ranks and original tickets. -/

namespace Gamelib.Distribution

variable {A : Type}

/-- Read a zero-based ticket from raw rows. Out-of-range tickets return none,
including every ticket of a table with zero total weight. -/
def drawFrom? (xs : List (A × Nat)) (t : Nat) : Option A :=
  if h : t < (xs.map Prod.snd).sum then some (select xs ⟨t,h⟩) else none

theorem drawFrom?_cons (a : A) (w t : Nat) (xs : List (A × Nat)) :
    drawFrom? ((a,w)::xs) t =
      if t < w then some a else drawFrom? xs (t-w) := by
  simp only [drawFrom?,List.map_cons,List.sum_cons,select]
  split <;> split <;> simp_all <;> omega

-- Stop on the first containing row without summing the full table.
private def lookup : List (A × Nat) → Nat → Option A
  | [], _ => none
  | (a,w)::xs, t => if t < w then some a else lookup xs (t-w)

@[csimp] private theorem drawFrom?_eq_lookup : @drawFrom? = @lookup := by
  funext A xs t
  induction xs generalizing t with
  | nil => simp [drawFrom?,lookup]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    rw [drawFrom?_cons,lookup,ih]

/-- Read a zero-based ticket from an external recording. -/
def draw? (d : Distribution A) (t : Nat) := drawFrom? d.entries t

theorem draw?_eq (d : Distribution A) (t : Nat) :
    d.draw? t = if h : t < (d.entries.map Prod.snd).sum then some (d.draw ⟨t,h⟩) else none := rfl

private def starts (offset : Nat) : List (A × Nat) → List (Nat × A)
  | [] => []
  | (a,w)::xs =>
    let rest := starts (offset+w) xs
    if w = 0 then rest else (offset,a)::rest

private def collectStarts (offset : Nat) (rev : List (Nat × A)) :
    List (A × Nat) → List (Nat × A)
  | [] => rev.reverse
  | (a,w)::xs =>
    collectStarts (offset+w) (if w = 0 then rev else (offset,a)::rev) xs

private theorem collectStarts_eq (offset : Nat) (rev : List (Nat × A)) (xs : List (A × Nat)) :
    collectStarts offset rev xs = rev.reverse ++ starts offset xs := by
  induction xs generalizing offset rev with
  | nil => simp [collectStarts,starts]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    by_cases zero : w = 0 <;> simp [collectStarts,starts,zero,ih]

private def startsTR (offset : Nat) (xs : List (A × Nat)) := collectStarts offset [] xs

@[csimp] private theorem starts_eq : @starts = @startsTR := by
  funext A offset xs
  exact (collectStarts_eq offset [] xs).symm

/-- First ticket of each positive-weight row, in original draw order. -/
def ticketStarts (d : Distribution A) := starts 0 d.entries

private theorem starts_sound (xs : List (A × Nat)) (offset t : Nat) (a : A)
    (hit : (t,a) ∈ starts offset xs) :
    offset ≤ t ∧ drawFrom? xs (t-offset) = some a := by
  induction xs generalizing offset with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨b,w⟩ := x
    rw [starts] at hit
    rw [drawFrom?_cons]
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
    (hit : drawFrom? xs t = some a) : ∃ i, (i,a) ∈ starts offset xs := by
  induction xs generalizing offset t with
  | nil => simp [drawFrom?] at hit
  | cons x xs ih =>
    obtain ⟨b,w⟩ := x
    rw [drawFrom?_cons] at hit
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

private def before : List (A × Nat) → Nat → Nat
  | [], _ => 0
  | (a,w)::xs, t =>
    (if event a then min t w else 0) + before xs (t-w)

private theorem before_zero (xs : List (A × Nat)) : before event xs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [before,ih]

-- Stop when the prefix is exhausted, even if more rows remain.
private def countBefore (acc t : Nat) : List (A × Nat) → Nat
  | [] => acc
  | (a,w)::xs =>
    if t = 0 then acc
    else countBefore (acc + if event a then min t w else 0) (t-w) xs

private theorem countBefore_eq (acc t : Nat) (xs : List (A × Nat)) :
    countBefore event acc t xs = acc + before event xs t := by
  induction xs generalizing acc t with
  | nil => simp [countBefore,before]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    by_cases zero : t = 0
    · simp [zero,countBefore,before_zero]
    · simp [zero,countBefore,before,ih,Nat.add_assoc]

private def beforeTR (xs : List (A × Nat)) (t : Nat) := countBefore event 0 t xs

@[csimp] private theorem before_eq : @before = @beforeTR := by
  funext A event xs t
  simpa [beforeTR] using (countBefore_eq event 0 t xs).symm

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

private theorem before_succ (xs : List (A × Nat)) (t : Nat) :
    before event xs (t+1) = before event xs t +
      if (drawFrom? xs t).any event then 1 else 0 := by
  induction xs generalizing t with
  | nil => simp [before,drawFrom?]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    rw [before,before,drawFrom?_cons]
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
      (drawFrom? xs t).any event ∧ before event xs t = rank := by
  induction xs generalizing offset rank t with
  | nil => simp [locate,drawFrom?]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    simp only [drawFrom?_cons,locate,before]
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
    (locate event offset rank xs).bind (fun t => drawFrom? xs (t-offset)) =
      drawFrom? (xs.filter fun x => event x.1) rank := by
  induction xs generalizing offset rank with
  | nil => simp [locate,drawFrom?]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    have skip (r : Nat) :
        (locate event (offset+w) r xs).bind (fun t => drawFrom? ((a,w)::xs) (t-offset)) =
          drawFrom? (xs.filter fun x => event x.1) r := by
      rw [← ih (offset+w) r]
      cases h : locate event (offset+w) r xs with
      | none => rfl
      | some t =>
        have bound := locate_ge event _ _ _ _ h
        simp only [Option.bind_some,drawFrom?_cons]
        rw [ite_eq_right (by omega : ¬ t-offset < w),Nat.sub_sub]
    by_cases ok : event a
    · simp only [locate,List.filter_cons,ok,↓reduceIte]
      rw [drawFrom?_cons]
      split
      · rename_i lt; simp [drawFrom?_cons,lt]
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

variable (old new : Distribution A)

theorem ticketsBefore_eq_of_prefix (t : Nat) (same : ∀ i < t, old.draw? i = new.draw? i) :
    old.ticketsBefore event t = new.ticketsBefore event t := by
  induction t with
  | zero => simp [ticketsBefore,before_zero]
  | succ t ih =>
    rw [ticketsBefore_succ,ticketsBefore_succ,same t (by omega),ih (fun i h => same i (by omega))]

end Gamelib.Distribution
