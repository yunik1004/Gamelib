import Gamelib.Core.Foundation.Sum
import Gamelib.Core.FirstDifference
import Gamelib.Core.Tickets.Rank

namespace Gamelib

/-- A deterministic stream of words in `[0, size)`. The state can include
a seed, a cursor or the internal state of a game-specific generator. -/
structure TicketSource (S : Type) (size : Nat) where
  next : S → Fin size × S

namespace TicketSource
variable {S A : Type} {size bound : Nat}

/-- Keep complete blocks of tickets and reject the final incomplete block. -/
def decode (bound : Nat) (word : Fin size) : Option (Fin bound) :=
  if h : 0 < bound ∧ word.val / bound < size / bound then
    some ⟨word.val % bound,Nat.mod_lt _ h.1⟩
  else none

/-- Every ticket has one representative in each complete block. -/
def encode (block : Fin (size / bound)) (ticket : Fin bound) : Fin size :=
  ⟨bound * block.val + ticket.val,by
    have pos : 0 < bound := Nat.zero_lt_of_lt ticket.isLt
    have h := Nat.mul_le_mul_left bound block.isLt
    rw [Nat.mul_succ] at h
    have cap := Nat.div_mul_le_self size bound
    rw [Nat.mul_comm] at cap
    omega⟩

theorem decode_encode (block : Fin (size / bound)) (ticket : Fin bound) :
    decode bound (encode block ticket) = some ticket := by
  have pos := Nat.zero_lt_of_lt ticket.isLt
  simp [decode,encode,Nat.mul_add_div pos,Nat.div_eq_of_lt ticket.isLt,
    Nat.mod_eq_of_lt ticket.isLt,pos,block.isLt]

/-- This bijection counts accepted words without assumptions about the generator. -/
theorem decode_iff (word : Fin size) (ticket : Fin bound) :
    decode bound word = some ticket ↔
      ∃ block : Fin (size / bound), encode block ticket = word ∧
        ∀ b : Fin (size / bound), encode b ticket = word → b = block := by
  constructor
  · unfold decode
    split
    · rename_i ok
      intro hit
      cases hit
      refine ⟨⟨word.val / bound,ok.2⟩,Fin.ext (Nat.div_add_mod _ _),?_⟩
      intro b eq
      apply Fin.ext
      have := congrArg (fun w : Fin size => w.val / bound) eq
      simpa [encode,Nat.mul_add_div ok.1,Nat.div_eq_of_lt (Nat.mod_lt _ ok.1)] using this
    · simp
  · rintro ⟨block,rfl,_⟩
    exact decode_encode _ _

variable (src : TicketSource S size)

/-- State after consuming exactly the specified number of source words. -/
def advance (seed : S) : Nat → S
  | 0 => seed
  | n+1 => advance (src.next seed).2 n

structure Sample (S : Type) (bound : Nat) where
  ticket : Option (Fin bound)
  state : S
  used : Nat
  deriving DecidableEq, Repr

private def search (bound : Nat) (seed : S) (used : Nat) : Nat → Sample S bound
  | 0 => ⟨none,seed,used⟩
  | n+1 =>
    let (word,next) := src.next seed
    match decode bound word with
    | some t => ⟨some t,next,used+1⟩
    | none => search bound next (used+1) n

/-- Try at most `fuel` words. A failed search consumes its budget and returns
the state from which to resume. -/
def sample (bound : Nat) (seed : S) (fuel : Nat) := src.search bound seed 0 fuel

/-- The result of converting the word at a zero-based stream position. -/
def ticketAt (bound : Nat) (seed : S) (i : Nat) :=
  decode bound (src.next (src.advance seed i)).1

private theorem search_spec (seed : S) (used fuel : Nat) :
    let r := src.search bound seed used fuel
    ∃ n, r.used = used+n ∧ r.state = src.advance seed n ∧
      match r.ticket with
      | none => n = fuel ∧ ∀ i < n, src.ticketAt bound seed i = none
      | some t => ∃ k < fuel, n = k+1 ∧ src.ticketAt bound seed k = some t ∧
          ∀ i < k, src.ticketAt bound seed i = none := by
  induction fuel generalizing seed used with
  | zero => exact ⟨0,rfl,rfl,rfl,by simp⟩
  | succ fuel ih =>
    simp only [search]
    cases first : decode bound (src.next seed).1 with
    | some t => exact ⟨1,rfl,rfl,0,by omega,rfl,first,by simp⟩
    | none =>
      obtain ⟨n,count,state,rest⟩ := ih (src.next seed).2 (used+1)
      refine ⟨n+1,by rw [count]; omega,state,?_⟩
      have prior (k : Nat) (h : ∀ i < k, src.ticketAt bound (src.next seed).2 i = none) :
          ∀ i < k+1, src.ticketAt bound seed i = none := by
        intro i hi
        cases i with
        | zero => exact first
        | succ i => exact h i (by omega)
      dsimp only at rest ⊢
      split at rest <;> rename_i hit <;> rw [hit]
      · exact ⟨by omega,prior _ rest.2⟩
      · obtain ⟨k,lt,eq,ok,miss⟩ := rest
        exact ⟨k+1,by omega,by omega,ok,prior _ miss⟩

/-- The saved state counts all rejected words and stops immediately after
the first accepted word, or at the budget if there was no match. -/
theorem sample_spec (bound : Nat) (seed : S) (fuel : Nat) :
    let r := src.sample bound seed fuel
    r.state = src.advance seed r.used ∧
      match r.ticket with
      | none => r.used = fuel ∧ ∀ i < fuel, src.ticketAt bound seed i = none
      | some t => ∃ k < fuel, r.used = k+1 ∧ src.ticketAt bound seed k = some t ∧
          ∀ i < k, src.ticketAt bound seed i = none := by
  obtain ⟨n,count,state,rest⟩ := src.search_spec (bound := bound) seed 0 fuel
  rw [Nat.zero_add] at count
  subst n
  refine ⟨state,?_⟩
  dsimp only [sample]
  split at rest
  · exact ⟨rest.1,by rw [← rest.1]; exact rest.2⟩
  · exact rest

theorem advance_add (seed : S) (n m : Nat) :
    src.advance seed (n+m) = src.advance (src.advance seed n) m := by
  induction n generalizing seed with
  | zero => simp [advance]
  | succ n ih => rw [Nat.succ_add,advance,advance,ih]

private theorem search_offset (bound : Nat) (seed : S) (used extra fuel : Nat) :
    src.search bound seed (extra+used) fuel =
      let r := src.search bound seed used fuel
      {r with used := extra+r.used} := by
  induction fuel generalizing seed used with
  | zero => rfl
  | succ fuel ih =>
    simp only [search,Nat.add_assoc]
    split
    · rfl
    · exact ih _ _

private theorem search_add (bound : Nat) (seed : S) (used n m : Nat) :
    src.search bound seed used (n+m) =
      let r := src.search bound seed used n
      match r.ticket with
      | some _ => r
      | none => src.search bound r.state r.used m := by
  induction n generalizing seed used with
  | zero => simp [search]
  | succ n ih =>
    simp only [Nat.succ_add,search]
    cases decode bound (src.next seed).1 with
    | none => exact ih _ _
    | some => rfl

/-- Splitting a search budget across frames preserves the ticket, state
and total number of consumed words. -/
theorem sample_add (bound : Nat) (seed : S) (n m : Nat) :
    src.sample bound seed (n+m) =
      let r := src.sample bound seed n
      match r.ticket with
      | some _ => r
      | none =>
          let next := src.sample bound r.state m
          {next with used := r.used+next.used} := by
  simp only [sample,search_add]
  split
  · rfl
  · simpa only [Nat.add_zero] using
      src.search_offset bound (src.search bound seed 0 n).state 0 (src.search bound seed 0 n).used m

/-- A successful draw records the accepted ticket and the number of words
consumed since the previous draw, including rejections. -/
structure Row (A : Type) where
  outcome : A
  ticket : Nat
  used : Nat
  deriving DecidableEq, Repr

inductive Status where
  | complete
  | exhausted (used : Nat)
  | tooLarge (required : Nat)
  deriving DecidableEq, Repr

structure Trace (S A : Type) where
  rows : List (Row A)
  state : S
  status : Status
  deriving DecidableEq, Repr

/-- Run one draw per table with a fresh attempt budget for each. A failed
draw stops the run and leaves all preceding rows available for inspection. -/
def run (fuel : Nat) (seed : S) : List (Distribution A) → Trace S A
  | [] => ⟨[],seed,.complete⟩
  | d :: ds =>
    let total := (d.entries.map Prod.snd).sum
    if size < total then ⟨[],seed,.tooLarge total⟩ else
      let r := src.sample total seed fuel
      match r.ticket with
      | none => ⟨[],r.state,.exhausted fuel⟩
      | some t =>
        let rest := run fuel r.state ds
        {rest with rows := ⟨d.draw t,t.val,r.used⟩ :: rest.rows}

namespace Internal

/-- Sum weights or word counts without constructing a list of intermediate values. -/
def sumBy (f : A → Nat) (xs : List A) := Gamelib.sumBy f xs

variable (reject : Nat → Prop) [DecidablePred reject]
  (sample : (n : Nat) → S → Sample S n) (spent : Nat → Nat)

/-- Accumulate successful rows in reverse order until the first failed draw.
The sampling policy specifies which totals fit and how to count exhausted words. -/
@[specialize] def collect (seed : S) (rev : List (Row A)) : List (Distribution A) → Trace S A
  | [] => ⟨rev.reverse,seed,.complete⟩
  | d :: ds =>
    let total := Distribution.totalWeight d.entries
    if reject total then ⟨rev.reverse,seed,.tooLarge total⟩ else
      let r := sample total seed
      match r.ticket with
      | none => ⟨rev.reverse,r.state,.exhausted (spent r.used)⟩
      | some t => collect r.state (⟨d.draw t,t.val,r.used⟩ :: rev) ds

theorem collect_eq (run : S → List (Distribution A) → Trace S A)
    (empty : ∀ s, run s [] = ⟨[],s,.complete⟩)
    (step : ∀ s d ds, run s (d :: ds) =
      let total := (d.entries.map Prod.snd).sum
      if reject total then ⟨[],s,.tooLarge total⟩ else
        let r := sample total s
        match r.ticket with
        | none => ⟨[],r.state,.exhausted (spent r.used)⟩
        | some t =>
          let rest := run r.state ds
          {rest with rows := ⟨d.draw t,t.val,r.used⟩ :: rest.rows})
    (seed : S) (rev : List (Row A)) (tables : List (Distribution A)) :
    collect reject sample spent seed rev tables =
      let rest := run seed tables
      {rest with rows := rev.reverse ++ rest.rows} := by
  induction tables generalizing seed rev with
  | nil => simp [collect,empty]
  | cons d ds ih =>
    by_cases h : reject (d.entries.map Prod.snd).sum
    · simp [collect,step,Distribution.totalWeight,h]
    cases ticket : (sample (d.entries.map Prod.snd).sum seed).ticket <;>
      simp [collect,step,Distribution.totalWeight,h,ticket,ih]

end Internal

private def runTR (fuel : Nat) (seed : S) (tables : List (Distribution A)) :=
  Internal.collect (size < ·) (fun n s => src.sample n s fuel) (fun _ => fuel) seed [] tables

@[csimp] private theorem run_eq_runTR : @run = @runTR := by
  funext S A size src fuel seed tables
  exact (Internal.collect_eq (size < ·) (fun n s => src.sample n s fuel) (fun _ => fuel)
    (src.run fuel) (fun _ => rfl) (fun _ _ _ => rfl) seed [] tables).symm

/-- An exhausted draw consumes all its attempts without emitting a row. -/
def Trace.consumed (trace : Trace S A) :=
  (trace.rows.map Row.used).sum + match trace.status with
    | .exhausted used => used
    | _ => 0

private def Trace.consumedTR (trace : Trace S A) :=
  Internal.sumBy Row.used trace.rows + match trace.status with
    | .exhausted used => used
    | _ => 0

@[csimp] private theorem Trace.consumed_eq : @Trace.consumed = @Trace.consumedTR := rfl

/-- Replaying the logged consumption from the initial seed recovers the final state. -/
theorem run_state (fuel : Nat) (seed : S) (tables : List (Distribution A)) :
    (src.run fuel seed tables).state = src.advance seed (src.run fuel seed tables).consumed := by
  induction tables generalizing seed with
  | nil => rfl
  | cons d ds ih =>
    simp only [run]
    split
    · rfl
    have h := src.sample_spec (d.entries.map Prod.snd).sum seed fuel
    dsimp only at h
    split
    · rename_i fail
      rw [fail] at h
      simpa [Trace.consumed,h.2.1] using h.1
    · let r := src.sample (d.entries.map Prod.snd).sum seed fuel
      change (src.run fuel r.state ds).state =
        src.advance seed ((r.used + _) + _)
      rw [Nat.add_assoc,advance_add,← h.1]
      exact ih _

/-- The first missing row identifies the stopped draw. -/
theorem run_status (fuel : Nat) (seed : S) (tables : List (Distribution A)) :
    let trace := src.run fuel seed tables
    match trace.status with
    | .complete => trace.rows.length = tables.length
    | .exhausted used => used = fuel ∧ trace.rows.length < tables.length
    | .tooLarge n => size < n ∧ ∃ d, tables[trace.rows.length]? = some d ∧
        (d.entries.map Prod.snd).sum = n := by
  induction tables generalizing seed with
  | nil => rfl
  | cons d ds ih =>
    simp only [run]
    by_cases big : size < (d.entries.map Prod.snd).sum
    · rw [ite_eq_left big]
      exact ⟨big,d,rfl,rfl⟩
    rw [ite_eq_right big]
    cases ok : (src.sample (d.entries.map Prod.snd).sum seed fuel).ticket with
    | none => exact ⟨rfl,by simp⟩
    | some t =>
      specialize ih (src.sample (d.entries.map Prod.snd).sum seed fuel).state
      dsimp only at ih ⊢
      split at ih <;> simp [ih]

/-- Each emitted row agrees with the corresponding table and uses at
least one word, within the per-draw budget. -/
theorem run_row (fuel : Nat) (seed : S) (tables : List (Distribution A)) (i : Nat)
    (row : Row A) (hit : (src.run fuel seed tables).rows[i]? = some row) :
    ∃ d, tables[i]? = some d ∧ d.draw? row.ticket = some row.outcome ∧
      0 < row.used ∧ row.used ≤ fuel := by
  induction tables generalizing seed i with
  | nil => simp [run] at hit
  | cons d ds ih =>
    simp only [run] at hit
    split at hit
    · simp at hit
    split at hit
    · simp at hit
    rename_i t ok
    cases i with
    | zero =>
      simp at hit
      subst row
      have h := src.sample_spec (d.entries.map Prod.snd).sum seed fuel
      dsimp only at h
      rw [ok] at h
      obtain ⟨k,lt,eq,_⟩ := h.2
      refine ⟨d,rfl,?_,?_⟩
      · rw [Distribution.draw?_eq,dite_eq_left t.isLt]
      · dsimp only
        omega
    | succ i =>
      simpa only [List.getElem?_cons_succ] using ih _ i (by simpa only [List.getElem?_cons_succ] using hit)

namespace Trace
variable {T : Type} [DecidableEq A]

private def diff (sameStop : Bool) : List (Row A) → List (Row A) → Option Nat
  | [],[] => if sameStop then none else some 0
  | x::xs,y::ys => if x = y then (diff sameStop xs ys).map Nat.succ else some 0
  | _,_ => some 0

-- Compare the final status only after every recorded draw agrees.
private def diffFast (same : Bool) (xs ys : List (Row A)) :=
  match firstDifferenceBy? id id xs ys with
  | some i => some i
  | none => if same then none else some xs.length

@[csimp] private theorem diff_fast : @diff = @diffFast := by
  funext A inst same xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> simp [diff,diffFast,firstDifferenceBy?]
  | cons x xs ih =>
    cases ys with
    | nil => simp [diff,diffFast,firstDifferenceBy?]
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        rw [diff,ite_eq_left rfl,ih]
        cases h : firstDifferenceBy? id id xs ys <;> cases same <;>
          simp [diffFast,firstDifferenceBy?,h]
      · simp [diff,diffFast,firstDifferenceBy?,eq]

/-- Compare outcomes, tickets and word counts, then the terminal status.
Generator states may have different types and are not compared. -/
def firstDifference (x : Trace S A) (y : Trace T A) : Option Nat :=
  diff (x.status == y.status) x.rows y.rows

theorem firstDifference_eq_none (x : Trace S A) (y : Trace T A) :
    x.firstDifference y = none ↔ x.rows = y.rows ∧ x.status = y.status := by
  unfold firstDifference
  generalize x.rows = xs
  generalize y.rows = ys
  induction xs generalizing ys with
  | nil => cases ys <;> simp [diff]
  | cons a xs ih =>
    cases ys with
    | nil => simp [diff]
    | cons b ys => by_cases h : a = b <;> simp [diff,h,ih]

private theorem diff_spec (xs ys : List (Row A)) (same : Bool) (i : Nat)
    (hit : diff same xs ys = some i) :
    (∀ j < i, xs[j]? = ys[j]?) ∧
      (xs[i]? ≠ ys[i]? ∨ (i = xs.length ∧ i = ys.length ∧ same = false)) := by
  induction xs generalizing ys i with
  | nil =>
    cases ys with
    | nil => cases same <;> simp [diff] at hit <;> simp [hit]
    | cons => simp [diff] at hit; subst i; simp
  | cons a xs ih =>
    cases ys with
    | nil => simp [diff] at hit; subst i; simp
    | cons b ys =>
      by_cases h : a = b
      · simp [diff,h] at hit
        obtain ⟨k,ok,rfl⟩ := hit
        obtain ⟨prior,bad⟩ := ih ys k ok
        refine ⟨?_,by simpa using bad⟩
        intro j lt
        cases j with
        | zero => simp [h]
        | succ j => simpa using prior j (by omega)
      · simp [diff,h] at hit
        subst i
        simp [h]

theorem firstDifference_spec {x : Trace S A} {y : Trace T A} {i : Nat}
    (hit : x.firstDifference y = some i) :
    (∀ j < i, x.rows[j]? = y.rows[j]?) ∧
      (x.rows[i]? ≠ y.rows[i]? ∨
        (i = x.rows.length ∧ i = y.rows.length ∧ x.status ≠ y.status)) := by
  simpa using diff_spec x.rows y.rows (x.status == y.status) i hit

/-- The first changed draw, terminal source status or final generator state.
A missing row means that one run stopped before this draw. -/
inductive Issue (S A : Type) where
  | row (index : Nat) (expected actual : Option (Row A))
  | status (expected actual : Status)
  | state (expected actual : S)
  deriving DecidableEq, Repr

variable [DecidableEq S] (expected saved : Trace S A)

/-- Compare every recorded field against a reference run. -/
def issue : Option (Issue S A) :=
  match expected.firstDifference saved with
  | some i =>
    let x := expected.rows[i]?
    let y := saved.rows[i]?
    if x = y then some (.status expected.status saved.status) else some (.row i x y)
  | none =>
    if expected.state = saved.state then none else some (.state expected.state saved.state)

theorem issue_eq_none : expected.issue saved = none ↔ expected = saved := by
  unfold issue
  cases h : expected.firstDifference saved with
  | none =>
    obtain ⟨rows,status⟩ := (firstDifference_eq_none _ _).mp h
    cases expected
    cases saved
    simp_all
  | some i =>
    have ne : expected ≠ saved := by
      rintro rfl
      have := (firstDifference_eq_none expected expected).mpr ⟨rfl,rfl⟩
      rw [this] at h; contradiction
    dsimp only
    split <;> simp [ne]

def Evidence : Issue S A → Prop
  | .row i x y =>
    (∀ j < i, expected.rows[j]? = saved.rows[j]?) ∧
      expected.rows[i]? = x ∧ saved.rows[i]? = y ∧ x ≠ y
  | .status x y =>
    expected.rows = saved.rows ∧ expected.status = x ∧ saved.status = y ∧ x ≠ y
  | .state x y =>
    expected.rows = saved.rows ∧ expected.status = saved.status ∧
      expected.state = x ∧ saved.state = y ∧ x ≠ y

theorem issue_evidence {bad : Issue S A} (hit : expected.issue saved = some bad) :
    expected.Evidence saved bad := by
  unfold issue at hit
  cases h : expected.firstDifference saved with
  | none =>
    obtain ⟨rows,status⟩ := (firstDifference_eq_none _ _).mp h
    rw [h] at hit
    dsimp only at hit
    split at hit
    · contradiction
    cases hit
    exact ⟨rows,status,rfl,rfl,by assumption⟩
  | some i =>
    obtain ⟨prior,fail⟩ := firstDifference_spec h
    rw [h] at hit
    dsimp only at hit
    split at hit
    · rename_i same
      cases hit
      obtain ⟨l,r,ne⟩ := fail.resolve_left (fun diff => diff same)
      refine ⟨List.ext_getElem (l.symm.trans r) ?_,rfl,rfl,ne⟩
      intro j jl jr
      have eq := prior j (by omega)
      simpa [jl,jr] using eq
    · cases hit
      exact ⟨prior,rfl,rfl,by assumption⟩

end Trace

/-- With a shared source and initial state, matching records also certify
that the next draw starts in the same state. -/
theorem run_eq_iff [DecidableEq A] (seed : S) (n m : Nat) (xs ys : List (Distribution A)) :
    (src.run n seed xs).firstDifference (src.run m seed ys) = none ↔
      src.run n seed xs = src.run m seed ys := by
  rw [Trace.firstDifference_eq_none]
  constructor
  · rintro ⟨rows,status⟩
    have eq : (src.run n seed xs).state = (src.run m seed ys).state := by
      rw [run_state,run_state]
      simp only [Trace.consumed,rows,status]
    generalize src.run n seed xs = left, src.run m seed ys = right at *
    cases left
    cases right
    simp_all
  · intro eq
    rw [eq]
    exact ⟨rfl,rfl⟩

end TicketSource
end Gamelib
