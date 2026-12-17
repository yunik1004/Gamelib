import Gamelib.Time.Order
import Gamelib.Time.Schedule.Booking

/-! Compare booking pairs in input order. For chronological input, the scan
stops at the first later booking starting at or after the current stop. -/

namespace Gamelib.BookingScan

abbrev Entry (I T C : Type) := (Booking I T × C) × Nat

namespace Internal

variable {I T C R : Type}
  (emit : Entry I T C → Entry I T C → Option R)
  (apart : ∀ a b, a.1.1.slot.stop ≤ b.1.1.slot.start → emit a b = none)

def pairs : List (Entry I T C) → List R
  | [] => []
  | a :: xs => xs.filterMap (emit a) ++ pairs xs

def start (a : Entry I T C) := a.1.1.slot.start

private def candidates (ordered : Bool) (a : Entry I T C) (xs : List (Entry I T C)) :=
  if ordered then xs.takeWhile (fun b => decide (start b < a.1.1.slot.stop)) else xs

def Sorted (ordered : Bool) (xs : List (Entry I T C)) :=
  ordered → xs.Pairwise (fun a b => start a ≤ start b)

include apart in
private theorem candidates_eq (ordered : Bool) (a : Entry I T C) (xs : List (Entry I T C))
    (sorted : Sorted ordered xs) :
    (candidates ordered a xs).filterMap (emit a) = xs.filterMap (emit a) := by
  cases ordered with
  | false => rfl
  | true =>
    specialize sorted rfl
    unfold candidates
    simp only [ite_true]
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      obtain ⟨later,tail⟩ := List.pairwise_cons.mp sorted
      rw [List.takeWhile_cons]
      split
      · rw [List.filterMap_cons,ih tail,List.filterMap_cons]
      · rename_i h
        have stop := Nat.le_of_not_gt (mt decide_eq_true h)
        symm
        apply List.filterMap_eq_nil_iff.mpr
        intro c m
        have bound : a.1.1.slot.stop ≤ start c := by
          rcases List.mem_cons.mp m with rfl | m
          · exact stop
          · exact Nat.le_trans stop (later c m)
        exact apart a c bound

def collect (ordered : Bool) (acc : List R) :
    List (Entry I T C) → List R
  | [] => acc.reverse
  | a :: xs =>
    let hits := (candidates ordered a xs).filterMap (emit a)
    collect ordered (hits.reverseAux acc) xs

def first (ordered : Bool) : List (Entry I T C) → Option R
  | [] => none
  | a :: xs =>
    match (candidates ordered a xs).findSome? (emit a) with
    | some hit => some hit
    | none => first ordered xs

include apart in
theorem collect_eq (ordered : Bool) (acc : List R)
    (xs : List (Entry I T C)) (sorted : Sorted ordered xs) :
    collect emit ordered acc xs = acc.reverse ++ pairs emit xs := by
  induction xs generalizing acc with
  | nil => simp [collect,pairs]
  | cons a xs ih =>
    have tail : Sorted ordered xs := fun h => (List.pairwise_cons.mp (sorted h)).2
    rw [collect,ih _ tail,candidates_eq emit apart ordered a xs tail,pairs]
    simp [List.reverseAux_eq]

include apart in
theorem first_eq (ordered : Bool) (xs : List (Entry I T C)) (sorted : Sorted ordered xs) :
    first emit ordered xs = (pairs emit xs).head? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail : Sorted ordered xs := fun h => (List.pairwise_cons.mp (sorted h)).2
    rw [first,← List.head?_filterMap,candidates_eq emit apart ordered a xs tail,
      pairs,List.head?_append,ih tail]
    cases (xs.filterMap (emit a)).head? <;> rfl

end Internal

open BookingScan.Internal

variable {I T C : Type}
  (clear : Booking I T × C → Booking I T × C → Bool)

private def failure (a b : Entry I T C) :=
  if clear a.1 b.1 then none else some (a.2,b.2)

private theorem skip (bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b)
    (a b : Entry I T C) (h : a.1.1.slot.stop ≤ b.1.1.slot.start) :
    failure clear a b = none := by simp [failure,bound _ _ h]

/-- All incompatible pairs of zero-based positions, ordered by the first index
and then by the second. The rule must accept disjoint chronological pairs. -/
def conflicts (ps : List (Booking I T × C))
    (_bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  let xs := ps.zipIdx
  collect (failure clear) (TimeOrder.check start xs) [] xs

private def row (xs : List (Entry I T C)) (a : Entry I T C) :=
  (xs.filter fun b => a.2 < b.2 && !clear a.1 b.1).map fun b => (a.2,b.2)

private theorem row_eq (a : Entry I T C) (xs : List (Entry I T C))
    (lt : ∀ b ∈ xs, a.2 < b.2) :
    xs.filterMap (failure clear a) = row clear xs a := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    specialize ih (fun c m => lt c (by simp [m]))
    unfold row at *
    cases h : clear a.1 b.1 <;> simp [failure,h,lt b (by simp)] at ih ⊢ <;> exact ih

private theorem indexed (ps : List (Booking I T × C)) (n : Nat) :
    Internal.pairs (failure clear) (ps.zipIdx n) =
      (ps.zipIdx n).flatMap (row clear (ps.zipIdx n)) := by
  induction ps generalizing n with
  | nil => rfl
  | cons a ps ih =>
    have later (b : Entry I T C) (mem : b ∈ ps.zipIdx (n+1)) : n < b.2 :=
      (List.mem_zipIdx (x := b.1) (i := b.2) mem).1
    rw [List.zipIdx_cons,Internal.pairs,List.flatMap_cons,row_eq clear _ _ later,ih]
    congr 1
    · simp [row]
    · rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro b mem
      simp [row,Nat.not_lt.mpr (Nat.le_of_lt (later b mem))]

/-- The scan reports the same ordered list as checking every pair of indices. -/
theorem conflicts_eq (ps : List (Booking I T × C))
    (bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :
    conflicts clear ps bound = ps.zipIdx.flatMap fun (x,i) =>
      (ps.zipIdx.filter fun (y,j) => i < j && !clear x y).map fun p => (i,p.2) := by
  unfold conflicts
  dsimp only
  rw [collect_eq _ (skip clear bound) _ _ _ (TimeOrder.check_iff ..).mp,indexed]
  rfl

/-- Check pair compatibility without requiring equality on assigned values. -/
def separated (ps : List (Booking I T × C))
    (_bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  let xs := ps.zipIdx
  (first (failure clear) (TimeOrder.check start xs) xs).isNone

private theorem pairs_empty (xs : List (Entry I T C)) :
    Internal.pairs (failure clear) xs = [] ↔
      xs.Pairwise (fun a b => clear a.1 b.1) := by
  induction xs with
  | nil => simp [Internal.pairs]
  | cons x xs ih =>
    simp [Internal.pairs,List.filterMap_eq_nil_iff,failure,ih,List.pairwise_cons]

theorem separated_iff (ps : List (Booking I T × C))
    (bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :
    separated clear ps bound ↔ ps.Pairwise (fun a b => clear a b) := by
  unfold separated
  dsimp only
  rw [first_eq _ (skip clear bound) _ _ (TimeOrder.check_iff ..).mp,Option.isNone_iff_eq_none,
    List.head?_eq_none_iff,pairs_empty]
  simpa [List.pairwise_map] using
    (List.pairwise_map (l := ps.zipIdx) (f := Prod.fst) (R := fun a b => clear a b)).symm

/-- The short-circuit check succeeds exactly when the full report is empty. -/
theorem conflicts_eq_nil_iff (ps : List (Booking I T × C))
    (bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :
    conflicts clear ps bound = [] ↔ separated clear ps bound := by
  unfold conflicts separated
  dsimp only
  rw [collect_eq _ (skip clear bound) _ _ _ (TimeOrder.check_iff ..).mp,
    first_eq _ (skip clear bound) _ _ (TimeOrder.check_iff ..).mp,
    Option.isNone_iff_eq_none,List.head?_eq_none_iff]
  rfl

end Gamelib.BookingScan
