import Gamelib.Time.Order.Delivery
import Gamelib.Core.BudgetIndex

/-! Seek by tick without changing the record type or discarding ties. -/

namespace Gamelib.TimeOrder

variable {A : Type} (tick : A → Nat)

/-- Each row points into the same chronological list. -/
structure Index {A : Type} (tick : A → Nat) where
  private mk ::
  private ordered : List A
  private rows : BudgetIndex (A × List A)

private def snapshots : List A → List (A × List A) → List (A × List A)
  | [], acc => acc
  | x :: xs, acc => snapshots xs ((x,xs) :: acc)

/-- Build once for repeated seeks. Equal ticks retain input order. -/
@[noinline] def prepare (records : List A) : Index tick :=
  let xs := sort tick records
  ⟨xs,BudgetIndex.inOrder (fun row => tick row.1) (snapshots xs [])⟩

variable {tick : A → Nat}

private def cursor (xs : List A) : Option (A × List A) → Cursor A
  | none => ⟨none,xs⟩
  | some (x,rest) => ⟨some x,rest⟩

/-- The last input wins a tie. Before the first record the entire list remains. -/
def Index.lookup (idx : Index tick) (t : Nat) := cursor idx.ordered (idx.rows.lookup t)

variable (tick)

private theorem skip (xs : List A) (t : Nat) (acc : List (A × List A))
    (late : ∀ x ∈ xs, t < tick x) :
    (snapshots xs acc).find? (fun a => tick a.1 ≤ t) = acc.find? (fun a => tick a.1 ≤ t) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp late
    rw [snapshots,ih _ rest,List.find?_cons]
    simp [Nat.not_le.mpr h]

private theorem seek (xs : List A) (t : Nat) (acc : List (A × List A))
    (all : List A) (initial : Option A)
    (ordered : xs.Pairwise fun a b => tick a ≤ tick b)
    (prev : cursor all (acc.find? fun a => tick a.1 ≤ t) = ⟨initial,xs⟩) :
    cursor all ((snapshots xs acc).find? fun a => tick a.1 ≤ t) =
      ⟨(xs.filter (fun x => tick x ≤ t)).getLast?.or initial,xs.filter (t < tick ·)⟩ := by
  induction xs generalizing initial acc with
  | nil => exact prev
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    by_cases due : tick x ≤ t
    · rw [snapshots,ih _ (some x) rest (by simp [due,cursor])]
      simp only [List.filter_cons,decide_eq_true due,ite_true,List.getLast?_cons,
        decide_eq_false (Nat.not_lt.mpr due),Bool.false_eq_true,ite_false]
      cases (xs.filter (fun a => tick a ≤ t)).getLast? <;> rfl
    · have late : ∀ y ∈ x :: xs, t < tick y :=
        List.forall_mem_cons.mpr ⟨by omega,fun y m => by have := first y m; omega⟩
      rw [skip _ _ _ _ late,prev,List.filter_eq_nil_iff.mpr (by simpa using late),
        List.filter_eq_self.mpr (by simpa using late)]
      rfl

theorem prepare_eq (records : List A) (t : Nat) :
    (prepare tick records).lookup t =
      ⟨((sort tick records).filter (fun x => tick x ≤ t)).getLast?,
        (sort tick records).filter (t < tick ·)⟩ := by
  simp only [prepare,Index.lookup,BudgetIndex.lookup_inOrder]
  simpa using seek tick _ t [] _ none (sort_ordered tick records) rfl

/-- Share the chronological suffix starting at the first record at or after the cut. -/
def Index.fromTick {tick : A → Nat} (idx : Index tick) : Nat → List A
  | 0 => idx.ordered
  | n+1 => (idx.lookup n).remaining

theorem prepare_fromTick (records : List A) (start : Nat) :
    (prepare tick records).fromTick start = (sort tick records).filter (start ≤ tick ·) := by
  cases start with
  | zero => exact (List.filter_eq_self.mpr (by simp)).symm
  | succ n => rw [Index.fromTick,prepare_eq]; rfl

/-- Records in [start, stop), with every tie in input order. Empty or reversed
bounds return an empty list without seeking. -/
def Index.range {tick : A → Nat} (idx : Index tick) (start stop : Nat) :=
  if start < stop then (idx.fromTick start).takeWhile (tick · < stop) else []

theorem prepare_range (records : List A) (start stop : Nat) :
    (prepare tick records).range start stop =
      (sort tick records).filter (fun x => start ≤ tick x && tick x < stop) := by
  unfold Index.range
  split
  · rename_i lt
    rw [prepare_fromTick]
    cases stop with
    | zero => omega
    | succ n =>
      simp only [Nat.lt_succ_iff]
      rw [takeWhile_eq_filter tick _ n ((sort_ordered tick records).filter _),List.filter_filter]
      simp only [Bool.and_comm]
  · symm
    apply List.filter_eq_nil_iff.mpr
    simp
    intros
    omega

/-- Every record at this exact tick, including earlier writes at the same tick. -/
def Index.atTick {tick : A → Nat} (idx : Index tick) (t : Nat) := idx.range t (t+1)

theorem prepare_atTick (records : List A) (t : Nat) :
    (prepare tick records).atTick t = records.filter (tick · == t) := by
  rw [Index.atTick,prepare_range,← sort_at_tick tick records t]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp
  omega

/-- Splitting a range keeps every record at the cut in the second batch. -/
theorem prepare_range_append (records : List A) (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    (prepare tick records).range a c =
      (prepare tick records).range a b ++ (prepare tick records).range b c := by
  cases b with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp [Index.range]
  | succ b =>
    rw [prepare_range,prepare_range,prepare_range]
    rw [split_through tick _ b ((sort_ordered tick records).filter _)]
    rw [List.filter_filter,List.filter_filter]
    congr 1 <;> apply List.filter_congr <;> intros <;> apply Bool.eq_iff_iff.mpr <;>
      simp <;> omega

/-- Start playback before tick zero, sharing the index's sorted records. -/
def Index.start {tick : A → Nat} (idx : Index tick) : Cursor A := ⟨none,idx.ordered⟩

theorem prepare_start (records : List A) :
    (prepare tick records).start = Cursor.start tick records := rfl

/-- The first batch includes tick zero and ends at the requested tick. -/
theorem start_advance (records : List A) (through : Nat) :
    (Cursor.start tick records).advance tick through =
      ((prepare tick records).range 0 (through+1),(prepare tick records).lookup through) := by
  simp [Cursor.start,Cursor.advance,drain_spec tick _ (sort_ordered tick records),
    prepare_range,prepare_eq,Nat.lt_succ_iff]

/-- Advancing delivers exactly the intervening records and agrees with a fresh seek. -/
theorem prepare_advance (records : List A) (a b : Nat) (le : a ≤ b) :
    ((prepare tick records).lookup a).advance tick b =
      (between tick (sort tick records) a b,(prepare tick records).lookup b) := by
  have ord := sort_ordered tick records
  have part : (sort tick records).filter (fun x => tick x ≤ b) =
      (sort tick records).filter (fun x => tick x ≤ a) ++ between tick (sort tick records) a b := by
    rw [split_through tick _ a (ord.filter _)]
    unfold between
    rw [List.filter_filter,List.filter_filter]
    congr 1 <;> apply List.filter_congr <;> intros <;> apply Bool.eq_iff_iff.mpr <;>
      simp <;> omega
  have next := drain_next tick _ ord a b le
  rw [drain_spec tick _ ord a,drain_spec tick _ ord b] at next
  simp only [prepare_eq,Cursor.advance,next,part,List.getLast?_append]

end Gamelib.TimeOrder
