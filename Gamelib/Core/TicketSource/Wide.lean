import Gamelib.Core.Tickets.Replay
import Gamelib.Core.TicketSource

namespace Gamelib.TicketSource
variable {S A : Type} {size bound : Nat}

/-- Append one low-order word to a block of high-order words. -/
def pushWord {n : Nat} (hi : Fin (size ^ n)) (lo : Fin size) : Fin (size ^ (n+1)) :=
  ⟨size * hi.val + lo.val,by
    rw [Nat.pow_succ,Nat.mul_comm (size ^ n)]
    have le := Nat.mul_le_mul_left size hi.isLt
    rw [Nat.mul_succ] at le
    omega⟩

/-- Each larger word has one decomposition into a prefix and a final word. -/
theorem pushWord_iff {n : Nat} (word : Fin (size ^ (n+1))) (hi : Fin (size ^ n)) (lo : Fin size) :
    pushWord hi lo = word ↔ word.val / size = hi.val ∧ word.val % size = lo.val := by
  constructor
  · rintro rfl
    have pos := Nat.zero_lt_of_lt lo.isLt
    simp [pushWord,Nat.mul_add_div pos,Nat.div_eq_of_lt lo.isLt,Nat.mod_eq_of_lt lo.isLt]
  · rintro ⟨high,low⟩
    apply Fin.ext
    simp only [pushWord,← high,← low,Nat.div_add_mod]

theorem pushWord_surjective {n : Nat} (word : Fin (size ^ (n+1))) :
    ∃ hi : Fin (size ^ n), ∃ lo : Fin size, pushWord hi lo = word := by
  have lt : word.val < size ^ n * size := by simpa only [Nat.pow_succ] using word.isLt
  have pos : 0 < size := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)
  exact ⟨⟨_,(Nat.div_lt_iff_lt_mul pos).mpr lt⟩,⟨_,Nat.mod_lt word.val pos⟩,
    (pushWord_iff _ _ _).mpr ⟨rfl,rfl⟩⟩

variable (src : TicketSource S size)

/-- Combine consecutive words, most significant first. Width zero represents
the empty block, which consumes nothing and yields zero. -/
def pack : (width : Nat) → TicketSource S (size ^ width)
  | 0 => ⟨fun seed => (⟨0,by simp⟩,seed)⟩
  | n+1 => ⟨fun seed =>
    let (hi,mid) := (pack n).next seed
    let (lo,last) := src.next mid
    (pushWord hi lo,last)⟩

theorem pack_state (width : Nat) (seed : S) :
    ((src.pack width).next seed).2 = src.advance seed width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    simp only [pack,ih,src.advance_add seed n 1]
    rfl

theorem pack_advance (width : Nat) (seed : S) (count : Nat) :
    (src.pack width).advance seed count = src.advance seed (width * count) := by
  induction count generalizing seed with
  | zero => simp [advance]
  | succ n ih =>
    rw [advance,pack_state,ih,Nat.mul_succ,Nat.add_comm,advance_add]

private def digits (size x : Nat) : Nat :=
  if h : 1 < size ∧ size ≤ x then digits size (x / size) + 1 else 1
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) h.1

/-- Minimum positive block width covering the ticket range. Bases zero and
one fall back to a single word so the usual capacity check can report failure. -/
def widthFor (size bound : Nat) := digits size (bound-1)

private theorem digits_le (base : 1 < size) (x : Nat) :
    ∀ n, digits size x ≤ n ↔ 0 < n ∧ x < size ^ n := by
  induction x using digits.induct size with
  | case1 x h ih =>
    intro n
    rw [digits,dite_eq_left h]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_le_succ_iff,ih,Nat.pow_succ,← Nat.div_lt_iff_lt_mul (by omega)]
      cases n <;> simp <;> omega
  | case2 x h =>
    intro n
    rw [digits,dite_eq_right h]
    cases n with
    | zero => simp
    | succ n =>
      have le := Nat.pow_le_pow_right (show 0 < size by omega) (show 1 ≤ n+1 by omega)
      rw [Nat.pow_one] at le
      omega

theorem widthFor_le_iff (base : 1 < size) (bound n : Nat) :
    widthFor size bound ≤ n ↔ 0 < n ∧ bound ≤ size ^ n := by
  rw [widthFor,digits_le base]
  have := Nat.pow_pos (n := n) (show 0 < size by omega)
  omega

theorem widthFor_one (fits : bound ≤ size) : widthFor size bound = 1 := by
  rw [widthFor,digits,dite_eq_right (by omega)]

theorem widthFor_pos (size bound : Nat) : 0 < widthFor size bound := by
  rw [widthFor,digits]
  split <;> omega

theorem widthFor_covers (base : 1 < size) (bound : Nat) :
    bound ≤ size ^ widthFor size bound :=
  ((widthFor_le_iff base bound _).mp (Nat.le_refl _)).2

private theorem sample_congr {size' : Nat} (other : TicketSource S size')
    (eq : size = size') (same : ∀ seed, ((src.next seed).1.val,(src.next seed).2) =
      ((other.next seed).1.val,(other.next seed).2)) (bound : Nat) (seed : S) (fuel : Nat) :
    src.sample bound seed fuel = other.sample bound seed fuel := by
  subst size'
  have h : src = other := by
    cases src with
    | mk next =>
      cases other with
      | mk next' =>
        congr 1
        funext s
        have eq := same s
        exact Prod.ext (Fin.ext (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  rw [h]

theorem pack_one_sample (bound : Nat) (seed : S) (fuel : Nat) :
    (src.pack 1).sample bound seed fuel = src.sample bound seed fuel := by
  apply sample_congr _ _ (Nat.pow_one _)
  intro s
  simp [pack,pushWord]

/-- Each attempt consumes the shortest positive block that covers the
ticket range. The recorded count always uses original source words. -/
def sampleWide (bound : Nat) (seed : S) (fuel : Nat) : Sample S bound :=
  let width := widthFor size bound
  if width = 1 then src.sample bound seed fuel else
    let r := (src.pack width).sample bound seed fuel
    {r with used := width * r.used}

theorem sampleWide_eq (bound : Nat) (seed : S) (fuel : Nat) :
    src.sampleWide bound seed fuel =
      let width := widthFor size bound
      let r := (src.pack width).sample bound seed fuel
      {r with used := width * r.used} := by
  simp only [sampleWide]
  split
  · rename_i h
    rw [h,pack_one_sample,Nat.one_mul]
  · rfl

theorem sampleWide_spec (bound : Nat) (seed : S) (fuel : Nat) :
    let width := widthFor size bound
    let r := src.sampleWide bound seed fuel
    r.state = src.advance seed r.used ∧
      match r.ticket with
      | none => r.used = width * fuel ∧ ∀ i < fuel, (src.pack width).ticketAt bound seed i = none
      | some t => ∃ k < fuel, r.used = width * (k+1) ∧
          (src.pack width).ticketAt bound seed k = some t ∧
          ∀ i < k, (src.pack width).ticketAt bound seed i = none := by
  have h := (src.pack (widthFor size bound)).sample_spec bound seed fuel
  simp only [sampleWide_eq]
  refine ⟨h.1.trans (src.pack_advance _ _ _),?_⟩
  have ok := h.2
  split at ok <;> rename_i hit <;> rw [hit]
  · exact ⟨congrArg _ ok.1,ok.2⟩
  · obtain ⟨k,lt,used,rest⟩ := ok
    exact ⟨k,lt,congrArg _ used,rest⟩

/-- Choose a block width independently for each table. The budget counts
attempts per draw and the trace counts original words. -/
def runWide (fuel : Nat) (seed : S) : List (Distribution A) → Trace S A
  | [] => ⟨[],seed,.complete⟩
  | d :: ds =>
    let total := (d.entries.map Prod.snd).sum
    if size ≤ 1 ∧ size < total then ⟨[],seed,.tooLarge total⟩ else
      let r := src.sampleWide total seed fuel
      match r.ticket with
      | none => ⟨[],r.state,.exhausted r.used⟩
      | some t =>
        let rest := runWide fuel r.state ds
        {rest with rows := ⟨d.draw t,t.val,r.used⟩ :: rest.rows}

private def runWideTR (fuel : Nat) (seed : S) (tables : List (Distribution A)) :=
  Internal.collect (fun n => size ≤ 1 ∧ size < n) (fun n s => src.sampleWide n s fuel) id
    seed [] tables

@[csimp] private theorem runWide_eq_runWideTR : @runWide = @runWideTR := by
  funext S A size src fuel seed tables
  exact (Internal.collect_eq (fun n => size ≤ 1 ∧ size < n) (fun n s => src.sampleWide n s fuel)
    id (src.runWide fuel) (fun _ => rfl) (fun _ _ _ => rfl) seed [] tables).symm

/-- Equal ticket mappings preserve the rejection sequence and final source
state, even when the two tables use different row boundaries. -/
theorem runWide_single_congr [DecidableEq A] (fuel : Nat) (seed : S)
    {x y : Distribution A} (same : ∀ t, x.draw? t = y.draw? t) :
    src.runWide fuel seed [x] = src.runWide fuel seed [y] := by
  let make (n : Nat) (draw : Nat → Option A) : Trace S A :=
    if size ≤ 1 ∧ size < n then ⟨[],seed,.tooLarge n⟩ else
      let r := src.sampleWide n seed fuel
      match r.ticket with
      | none => ⟨[],r.state,.exhausted r.used⟩
      | some t => ⟨((draw t.val).map fun a => Row.mk a t.val r.used).toList,r.state,.complete⟩
  have one (d : Distribution A) :
      src.runWide fuel seed [d] = make (d.entries.map Prod.snd).sum d.draw? := by
    simp only [runWide,make]
    split
    · rfl
    split
    · rfl
    · rename_i t _
      rw [Distribution.draw?_eq,dite_eq_left t.isLt]
      rfl
  have eq := x.total_eq_of_no_change y ((x.firstTicketChange_eq_none y).mpr same)
  rw [one,one,eq,funext same]

theorem runWide_state (fuel : Nat) (seed : S) (tables : List (Distribution A)) :
    (src.runWide fuel seed tables).state =
      src.advance seed (src.runWide fuel seed tables).consumed := by
  induction tables generalizing seed with
  | nil => rfl
  | cons d ds ih =>
    simp only [runWide]
    split
    · rfl
    have state := (src.sampleWide_spec (d.entries.map Prod.snd).sum seed fuel).1
    split
    · simpa [Trace.consumed] using state
    · let r := src.sampleWide (d.entries.map Prod.snd).sum seed fuel
      change (src.runWide fuel r.state ds).state =
        src.advance seed ((r.used + _) + _)
      rw [Nat.add_assoc,advance_add,← state]
      exact ih _

/-- Switching to automatic widths preserves every field of an existing
single-word replay when all tables fit. -/
theorem runWide_eq_run (fuel : Nat) (seed : S) (tables : List (Distribution A))
    (fits : ∀ d ∈ tables, (d.entries.map Prod.snd).sum ≤ size) :
    src.runWide fuel seed tables = src.run fuel seed tables := by
  induction tables generalizing seed with
  | nil => rfl
  | cons d ds ih =>
    rw [List.forall_mem_cons] at fits
    have small := Nat.not_lt.mpr fits.1
    simp only [runWide,run,small,and_false,ite_false,sampleWide,widthFor_one fits.1,ite_true]
    split
    · rename_i miss
      have h := (src.sample_spec (d.entries.map Prod.snd).sum seed fuel).2
      rw [miss] at h
      rw [h.1,miss]
    · rename_i ok
      rw [ok,ih _ fits.2]

theorem runWide_row (fuel : Nat) (seed : S) (tables : List (Distribution A)) (i : Nat)
    (row : Row A) (hit : (src.runWide fuel seed tables).rows[i]? = some row) :
    ∃ d, tables[i]? = some d ∧ d.draw? row.ticket = some row.outcome ∧
      ∃ k < fuel, row.used = widthFor size (d.entries.map Prod.snd).sum * (k+1) := by
  induction tables generalizing seed i with
  | nil => simp [runWide] at hit
  | cons d ds ih =>
    simp only [runWide] at hit
    split at hit
    · simp at hit
    split at hit
    · simp at hit
    rename_i t ok
    cases i with
    | zero =>
      simp at hit
      subst row
      have h := (src.sampleWide_spec (d.entries.map Prod.snd).sum seed fuel).2
      rw [ok] at h
      obtain ⟨k,lt,eq,_⟩ := h
      refine ⟨d,rfl,?_,k,lt,eq⟩
      rw [Distribution.draw?_eq,dite_eq_left t.isLt]
    | succ i =>
      simpa only [List.getElem?_cons_succ] using ih _ i (by simpa only [List.getElem?_cons_succ] using hit)

theorem runWide_status (fuel : Nat) (seed : S) (tables : List (Distribution A)) :
    let trace := src.runWide fuel seed tables
    match trace.status with
    | .complete => trace.rows.length = tables.length
    | .exhausted used => ∃ d, tables[trace.rows.length]? = some d ∧
        used = widthFor size (d.entries.map Prod.snd).sum * fuel
    | .tooLarge n => size ≤ 1 ∧ size < n ∧ ∃ d, tables[trace.rows.length]? = some d ∧
        (d.entries.map Prod.snd).sum = n := by
  induction tables generalizing seed with
  | nil => rfl
  | cons d ds ih =>
    simp only [runWide]
    by_cases big : size ≤ 1 ∧ size < (d.entries.map Prod.snd).sum
    · rw [ite_eq_left big]
      exact ⟨big.1,big.2,d,rfl,rfl⟩
    rw [ite_eq_right big]
    cases ok : (src.sampleWide (d.entries.map Prod.snd).sum seed fuel).ticket with
    | none =>
      have h := (src.sampleWide_spec (d.entries.map Prod.snd).sum seed fuel).2
      rw [ok] at h
      exact ⟨d,rfl,h.1⟩
    | some t =>
      specialize ih (src.sampleWide (d.entries.map Prod.snd).sum seed fuel).state
      dsimp only at ih ⊢
      split at ih <;> simp [ih]

theorem sampleWide_add (bound : Nat) (seed : S) (n m : Nat) :
    src.sampleWide bound seed (n+m) =
      let r := src.sampleWide bound seed n
      match r.ticket with
      | some _ => r
      | none =>
        let next := src.sampleWide bound r.state m
        {next with used := r.used+next.used} := by
  simp only [sampleWide_eq,sample_add]
  cases h : ((src.pack (widthFor size bound)).sample bound seed n).ticket <;> simp [Nat.mul_add,h]

/-- Continue a single interrupted draw from its saved state. Include the
words rejected before the interruption in the final row or exhaustion count. -/
def retryWide (extra : Nat) (seed : S) (used : Nat) (table : Distribution A) : Trace S A :=
  match src.runWide extra seed [table] with
  | ⟨[],state,.exhausted n⟩ => ⟨[],state,.exhausted (used+n)⟩
  | ⟨row::rows,state,status⟩ => ⟨{row with used := used+row.used}::rows,state,status⟩
  | t => t

theorem runWide_single_add (fuel extra : Nat) (seed : S) (table : Distribution A) :
    src.runWide (fuel+extra) seed [table] =
      match src.runWide fuel seed [table] with
      | ⟨[],state,.exhausted used⟩ => src.retryWide extra state used table
      | t => t := by
  simp only [retryWide,runWide]
  split
  · rfl
  rw [sampleWide_add]
  dsimp only
  cases hit : (src.sampleWide (table.entries.map Prod.snd).sum seed fuel).ticket with
  | some t => simp only [hit]
  | none =>
    dsimp only
    split <;> rfl

private theorem runWide_cons (fuel : Nat) (seed : S) (d : Distribution A)
    (ds : List (Distribution A)) :
    src.runWide fuel seed (d::ds) =
      match src.runWide fuel seed [d] with
      | ⟨[],state,status⟩ => ⟨[],state,status⟩
      | ⟨row::_,state,_⟩ =>
        let tail := src.runWide fuel state ds
        {tail with rows := row :: tail.rows} := by
  simp only [runWide]
  split
  · rfl
  split <;> rfl

/-- Recover the original attempt budget from the word count of an exhausted draw. -/
theorem exhausted_attempts {fuel : Nat} {seed state : S} {used : Nat} {d : Distribution A}
    (hit : src.runWide fuel seed [d] = ⟨[],state,.exhausted used⟩) :
    used / widthFor size (d.entries.map Prod.snd).sum = fuel := by
  have h := src.runWide_status fuel seed [d]
  simp [hit] at h
  rw [h,Nat.mul_div_cancel_left _ (widthFor_pos _ _)]

/-- Increase the per-draw attempt budget of a previous `runWide` on the same
tables. The interrupted draw receives only the added attempts. -/
def resumeWide (extra : Nat) (tables : List (Distribution A)) (saved : Trace S A) :
    Trace S A :=
  match saved.status with
  | .exhausted used =>
    match tables.drop saved.rows.length with
    | [] => saved
    | d::ds =>
      match src.retryWide extra saved.state used d with
      | ⟨[],state,status⟩ => ⟨saved.rows,state,status⟩
      | ⟨row::_,state,_⟩ =>
        let fuel := used / widthFor size (Distribution.totalWeight d.entries)
        let tail := src.runWide (fuel+extra) state ds
        {tail with rows := saved.rows ++ row :: tail.rows}
  | _ => saved

private theorem resumeWide_cons (extra : Nat) (d : Distribution A) (ds : List (Distribution A))
    (row : Row A) (saved : Trace S A) :
    src.resumeWide extra (d::ds) {saved with rows := row :: saved.rows} =
      let out := src.resumeWide extra ds saved
      {out with rows := row :: out.rows} := by
  simp only [resumeWide,List.length_cons,List.drop_succ_cons]
  split
  · split
    · rfl
    split <;> rfl
  · rfl

theorem resumeWide_runWide (fuel extra : Nat) (seed : S) (tables : List (Distribution A)) :
    src.resumeWide extra tables (src.runWide fuel seed tables) =
      src.runWide (fuel+extra) seed tables := by
  induction tables generalizing seed with
  | nil => rfl
  | cons d ds ih =>
    rw [src.runWide_cons fuel seed d ds,src.runWide_cons (fuel+extra) seed d ds,
      src.runWide_single_add]
    cases hit : src.runWide fuel seed [d] with
    | mk rows state status =>
      cases rows with
      | nil =>
        cases status with
        | complete | tooLarge => rfl
        | exhausted used =>
          simp only [resumeWide,Distribution.totalWeight,List.length_nil,List.drop_zero,src.exhausted_attempts hit]
          split <;> rfl
      | cons row rows =>
        dsimp only
        rw [resumeWide_cons]
        simp only [ih]

variable [DecidableEq S] [DecidableEq A]

/-- Reproduce the saved trace from the original seed and attempt budget.
Continue only if every field agrees, including the final generator state. -/
def checkedResumeWide (fuel extra : Nat) (seed : S) (tables : List (Distribution A))
    (saved : Trace S A) : Except (Trace.Issue S A) (Trace S A) :=
  match (src.runWide fuel seed tables).issue saved with
  | some bad => .error bad
  | none => .ok (src.resumeWide extra tables saved)

theorem checkedResumeWide_ok_iff (fuel extra : Nat) (seed : S) (tables : List (Distribution A))
    (saved out : Trace S A) :
    src.checkedResumeWide fuel extra seed tables saved = .ok out ↔
      saved = src.runWide fuel seed tables ∧ out = src.runWide (fuel+extra) seed tables := by
  unfold checkedResumeWide
  cases h : (src.runWide fuel seed tables).issue saved with
  | none =>
    have eq := (Trace.issue_eq_none _ _).mp h
    subst saved
    simp [resumeWide_runWide,eq_comm]
  | some bad =>
    have ne : saved ≠ src.runWide fuel seed tables := fun eq =>
      by rw [(Trace.issue_eq_none _ _).mpr eq.symm] at h; contradiction
    simp [ne]

theorem checkedResumeWide_error {fuel extra : Nat} {seed : S} {tables : List (Distribution A)}
    {saved : Trace S A} {bad : Trace.Issue S A}
    (hit : src.checkedResumeWide fuel extra seed tables saved = .error bad) :
    (src.runWide fuel seed tables).Evidence saved bad := by
  unfold checkedResumeWide at hit
  split at hit
  · cases hit
    exact Trace.issue_evidence _ _ (by assumption)
  · contradiction

end Gamelib.TicketSource
