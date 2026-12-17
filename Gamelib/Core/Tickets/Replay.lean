import Gamelib.Core.Tickets.Rank

/-! Compare draw tables in ticket order and detect the first incompatible recording. -/

namespace Gamelib.Distribution

variable {A : Type}

variable (event : A → Bool)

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

private theorem lookup_nil (t : Nat) : drawFrom? ([] : List (A × Nat)) t = none := by
  simp [drawFrom?]

private theorem scanPairs_spec (xs : List (A × Nat)) (ys : List (B × Nat)) (base : Nat) :
    Earliest (fun i => test (drawFrom? xs i) (drawFrom? ys i)) base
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
    simp [lookup_nil,drawFrom?_cons,h.1,h.2]
  case case4 no ih =>
    rw [ite_eq_right no]
    apply Earliest.skip ih
    · intro i lt
      simp only [lookup_nil,drawFrom?_cons,ite_eq_left lt]
      exact fun hit => no ⟨by omega,hit⟩
    · intro i
      simp [lookup_nil,drawFrom?_cons,Nat.not_lt_of_le (Nat.le_add_right _ _)]
  case case5 h =>
    rw [ite_eq_left h]
    apply Earliest.here
    simp [lookup_nil,drawFrom?_cons,h.1,h.2]
  case case6 no ih =>
    rw [ite_eq_right no]
    apply Earliest.skip ih
    · intro i lt
      simp only [lookup_nil,drawFrom?_cons,ite_eq_left lt]
      exact fun hit => no ⟨by omega,hit⟩
    · intro i
      simp [lookup_nil,drawFrom?_cons,Nat.not_lt_of_le (Nat.le_add_right _ _)]
  case case7 h =>
    rw [ite_eq_left h]
    apply Earliest.here
    simp [drawFrom?_cons,h.1,h.2.1,h.2.2]
  case case8 no le ih =>
    rw [ite_eq_right no,ite_eq_left le]
    apply Earliest.skip ih
    · intro i lt
      simp only [drawFrom?_cons,ite_eq_left lt,ite_eq_left (Nat.lt_of_lt_of_le lt le)]
      exact fun hit => no ⟨by omega,by omega,hit⟩
    · intro i
      simp [drawFrom?_cons,Nat.not_lt_of_le (Nat.le_add_right _ _)]
      split <;> split <;> grind
  case case9 no gt ih =>
    rw [ite_eq_right no,ite_eq_right gt]
    apply Earliest.skip ih
    · intro i lt
      simp only [drawFrom?_cons,ite_eq_left lt,ite_eq_left (Nat.lt_trans lt (Nat.lt_of_not_le gt))]
      exact fun hit => no ⟨by omega,by omega,hit⟩
    · intro i
      simp [drawFrom?_cons,Nat.not_lt_of_le (Nat.le_add_right _ _)]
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
  simpa [matchingTickets,countTickets] using old.matchingTickets_le_of_replay (fun _ => true) new safe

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
