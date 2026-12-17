import Gamelib.Core.Foundation.Sum

namespace Gamelib

/-- A full pool holds capacity uses. Serial recharge restores one use every period ticks
while the pool is below capacity. -/
structure Recharge where
  capacity : Nat
  period : Nat
  positive : 0 < period := by decide
  deriving Repr

namespace Recharge

/-- Remaining ticks until the pool is full, including partial progress. -/
structure State (pool : Recharge) where
  debt : Nat
  bounded : debt ≤ pool.capacity * pool.period
  deriving Repr

def full (pool : Recharge) : State pool := ⟨0,Nat.zero_le _⟩

namespace State
variable {pool : Recharge} (s : State pool)

def advance (elapsed : Nat) : State pool :=
  ⟨s.debt - elapsed,Nat.le_trans (Nat.sub_le ..) s.bounded⟩

theorem advance_add (a b : Nat) :
    (s.advance a).advance b = s.advance (a+b) := by simp [advance,Nat.sub_sub]

def available := (pool.capacity * pool.period - s.debt) / pool.period

theorem available_iff (n : Nat) :
    n ≤ s.available ↔ s.debt + n * pool.period ≤ pool.capacity * pool.period := by
  have := s.bounded
  rw [available,Nat.le_div_iff_mul_le pool.positive]
  omega

/-- The first delay that permits the entire request. No delay can help
when the request exceeds the pool's capacity. -/
def waitFor (n : Nat) : Option Nat :=
  if n ≤ pool.capacity then some (s.debt + n * pool.period - pool.capacity * pool.period)
  else none

theorem waitFor_spec (n elapsed : Nat) :
    n ≤ (s.advance elapsed).available ↔ ∃ d, s.waitFor n = some d ∧ d ≤ elapsed := by
  rw [available_iff]
  simp only [advance,waitFor]
  split
  · rename_i le
    have := Nat.mul_le_mul_right pool.period le
    simp; omega
  · rename_i gt
    have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge gt) pool.positive
    simp; omega

def spend? (n : Nat) : Option (State pool) :=
  if h : s.debt + n * pool.period ≤ pool.capacity * pool.period then
    some ⟨s.debt + n * pool.period,h⟩
  else none

theorem spend?_iff (n : Nat) : (s.spend? n).isSome ↔ n ≤ s.available := by
  rw [available_iff,spend?]
  split <;> simp_all

end State

/-- Elapsed ticks since the previous attempt, then the number of uses requested. -/
structure Request where
  elapsed : Nat
  amount : Nat
  deriving Repr, DecidableEq

/-- The delay starts at the rejected request. A missing delay means the
request exceeds capacity. -/
structure Rejection where
  index : Nat
  available : Nat
  wait : Option Nat
  deriving Repr, DecidableEq

variable {pool : Recharge}

section Replay
variable {S : Type} (advance : S → Nat → S) (spend : S → Nat → Option S)
    (available : S → Nat) (waitFor : S → Nat → Option Nat)

/-- Replay from a given index, accumulating prior rejections in reverse order. -/
def replay (s : S) (index : Nat) (rejected : List Rejection) :
    List Request → S × List Rejection
  | [] => (s,rejected.reverse)
  | r :: rs =>
    let now := advance s r.elapsed
    match spend now r.amount with
    | some next => replay next (index+1) rejected rs
    | none =>
      replay now (index+1) (⟨index,available now,waitFor now r.amount⟩ :: rejected) rs

/-- Stop at the first denied request, using the same diagnostics as replay. -/
def firstRejection (s : S) (index : Nat) : List Request → Option Rejection
  | [] => none
  | r :: rs =>
    let now := advance s r.elapsed
    match spend now r.amount with
    | some next => firstRejection next (index+1) rs
    | none => some ⟨index,available now,waitFor now r.amount⟩

private theorem replay_head (s : S) (index : Nat) (prior : List Rejection) (rs : List Request) :
    (replay advance spend available waitFor s index prior rs).2.head? =
      prior.reverse.head?.or (firstRejection advance spend available waitFor s index rs) := by
  induction rs generalizing s index prior with
  | nil => cases h : prior.reverse <;> simp [replay,firstRejection,h]
  | cons r rs ih =>
    rw [replay,firstRejection]
    cases spend (advance s r.elapsed) r.amount <;> simp only <;> rw [ih]
    · rw [List.reverse_cons,List.head?_append]
      cases prior.reverse.head? <;> rfl

theorem firstRejection_eq (s : S) (index : Nat) (rs : List Request) :
    firstRejection advance spend available waitFor s index rs =
      (replay advance spend available waitFor s index [] rs).2.head? := by
  rw [replay_head]
  rfl

theorem firstRejection_last_iff (s : S) (index : Nat) (rs : List Request) (r : Request) :
    let first := firstRejection advance spend available waitFor s index
    (first (rs ++ [r])).map Rejection.index = some (index + rs.length) ↔
      first rs = none ∧ first (rs ++ [r]) ≠ none := by
  induction rs generalizing s index with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.add_zero,firstRejection]
    cases spend (advance s r.elapsed) r.amount <;> simp
  | cons a rs ih =>
    simp only [List.cons_append,List.length_cons,firstRejection]
    cases spend (advance s a.elapsed) a.amount with
    | none => simp
    | some next =>
      rw [show index + (rs.length + 1) = index + 1 + rs.length by omega]
      exact ih next (index+1)

private theorem clean (s out : S) (index : Nat) (rejected : List Rejection)
    (rs : List Request) :
    replay advance spend available waitFor s index rejected rs = (out,[]) ↔
      rejected = [] ∧ replay advance spend available waitFor s 0 [] rs = (out,[]) := by
  induction rs generalizing s index rejected with
  | nil => simp [replay,and_comm]
  | cons r rs ih =>
    rw [replay,replay]
    cases spend (advance s r.elapsed) r.amount <;> simp only <;> rw [ih,ih _ 1] <;> simp

theorem replay_cons_iff (s out : S) (r : Request) (rs : List Request) :
    replay advance spend available waitFor s 0 [] (r :: rs) = (out,[]) ↔
      ∃ next, spend (advance s r.elapsed) r.amount = some next ∧
        replay advance spend available waitFor next 0 [] rs = (out,[]) := by
  rw [replay]
  cases spend (advance s r.elapsed) r.amount <;>
    simp [clean advance spend available waitFor _ _ 1]

end Replay

/-- Rejected requests spend nothing. Elapsed time still counts. -/
def State.run (s : State pool) (requests : List Request) := replay State.advance State.spend? State.available State.waitFor s 0 [] requests

theorem State.run_cons_iff (start out : State pool) (r : Request) (rs : List Request) :
    start.run (r :: rs) = (out,[]) ↔
      ∃ next, (start.advance r.elapsed).spend? r.amount = some next ∧ next.run rs = (out,[]) :=
  replay_cons_iff State.advance State.spend? State.available State.waitFor start out r rs

private def peak (period debt prior : Nat) : List Request → Nat
  | [] => max prior debt
  | r :: rs => peak period (debt - r.elapsed + r.amount * period) (max prior debt) rs

private theorem peak_ge (period debt prior : Nat) (rs : List Request) :
    max prior debt ≤ peak period debt prior rs := by
  induction rs generalizing debt prior with
  | nil => exact Nat.le_refl _
  | cons r rs ih => exact Nat.le_trans (Nat.le_max_left ..) (ih _ _)

/-- Smallest full pool that can serve the entire trace at this period. -/
def minimumCapacity (period : Nat) (requests : List Request) (_positive : 0 < period := by decide) :=
  (peak period 0 0 requests + period - 1) / period

private theorem replay_ok (requests : List Request) (s : State pool) (index prior : Nat)
    (rejected : List Rejection) (ok : prior ≤ pool.capacity * pool.period) :
    (replay State.advance State.spend? State.available State.waitFor s index rejected requests).2 = [] ↔ rejected = [] ∧
      peak pool.period s.debt prior requests ≤ pool.capacity * pool.period := by
  induction requests generalizing s index prior rejected with
  | nil => simp [replay,peak,Nat.max_le,ok,s.bounded]
  | cons r rs ih =>
    have bound := Nat.max_le.mpr ⟨ok,s.bounded⟩
    rw [replay,peak]
    simp only [State.spend?,State.advance]
    by_cases h : s.debt - r.elapsed + r.amount * pool.period ≤ pool.capacity * pool.period
    · simp only [h, ↓reduceDIte]
      exact ih _ _ _ _ bound
    · simp only [h, ↓reduceDIte]
      rw [ih _ _ _ _ bound]
      simp only [List.cons_ne_nil,false_and,false_iff]
      exact fun m => h (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (peak_ge ..) m.2))

theorem minimumCapacity_spec (p : Recharge) (requests : List Request) :
    (p.full.run requests).2 = [] ↔ minimumCapacity p.period requests p.positive ≤ p.capacity := by
  rw [State.run,replay_ok _ _ _ 0 _ (Nat.zero_le _),and_iff_right rfl,minimumCapacity,
    Nat.le_iff_lt_add_one (x := (_ / p.period)),
    Nat.div_lt_iff_lt_mul p.positive,Nat.succ_mul]
  have := p.positive
  simp only [full]
  omega

/-- Total stock needed if no uses return during the trace. -/
def requested (rs : List Request) := sumBy Request.amount rs

/-- Total elapsed ticks, including the first delay. -/
def duration (rs : List Request) := sumBy Request.elapsed rs

private theorem minimum_le_iff {period : Nat} (pos : 0 < period) (rs : List Request) (cap : Nat) :
    minimumCapacity period rs pos ≤ cap ↔ peak period 0 0 rs ≤ cap * period := by
  rw [minimumCapacity,Nat.le_iff_lt_add_one (x := _ / period),
    Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
  omega

theorem minimumCapacity_le_requested (period : Nat) (rs : List Request) (pos : 0 < period) :
    minimumCapacity period rs pos ≤ requested rs := by
  rw [minimum_le_iff]
  suffices ∀ d prior, peak period d prior rs ≤ max prior (requested rs * period + d) by
    simpa using this 0 0
  induction rs with
  | nil => simp [peak,requested]
  | cons r rs ih =>
    intro d prior
    rw [peak]
    apply Nat.le_trans (ih _ _)
    simp only [requested,sumBy_eq,List.map_cons,List.sum_cons,Nat.add_mul]
    omega

private theorem scale_max {u v x y a b : Nat} (prev : u * b ≤ v * a) (debt : x * b ≤ y * a) :
    max u x * b ≤ max v y * a := by
  have left := Nat.mul_le_mul_right a (Nat.le_max_left v y)
  have right := Nat.mul_le_mul_right a (Nat.le_max_right v y)
  rcases Nat.le_total u x with h|h
  · rw [Nat.max_eq_right h]; omega
  · rw [Nat.max_eq_left h]; omega

private theorem peak_mono {a b : Nat} (le : a ≤ b) (rs : List Request)
    (x y u v : Nat) (debt : x * b ≤ y * a) (prev : u * b ≤ v * a) :
    peak a x u rs * b ≤ peak b y v rs * a := by
  induction rs generalizing x y u v with
  | nil => exact scale_max prev debt
  | cons r rs ih =>
    have next : (x - r.elapsed + r.amount * a) * b ≤ (y - r.elapsed + r.amount * b) * a := by
      rw [Nat.add_mul,Nat.add_mul,Nat.sub_mul,Nat.sub_mul,Nat.mul_right_comm r.amount]
      have := Nat.mul_le_mul_left r.elapsed le
      omega
    exact ih _ _ _ _ next (scale_max prev debt)

theorem minimumCapacity_mono {a b : Nat} (rs : List Request) (pos : 0 < a) (le : a ≤ b) :
    minimumCapacity a rs pos ≤ minimumCapacity b rs (Nat.lt_of_lt_of_le pos le) := by
  have pb := Nat.lt_of_lt_of_le pos le
  rw [minimum_le_iff]
  apply Nat.le_of_mul_le_mul_right _ pb
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (peak_mono le rs 0 0 0 0 (by simp) (by simp))
    (Nat.mul_le_mul_right a ((minimum_le_iff pb rs _).mp (Nat.le_refl _)))

end Recharge
end Gamelib
