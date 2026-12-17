import Gamelib.Time.Capacity.Peak.Score
import Gamelib.Time.Order.Index

/-! Reuse the active-task index and ordered boundaries across checks on one calendar. -/

namespace Gamelib.Capacity

/-- Point lookups and a cursor over the remaining changes for one owner. -/
structure AuditIndex (T : Type) where
  private mk ::
  lookup : Nat → List T
  private changes : TimeOrder.Index (id : Nat → Nat)

variable {T I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

/-- Prepare once per owner. The check and the time interval can vary on each query. -/
@[noinline] def auditIndex : AuditIndex T :=
  ⟨(index owner bookings).lookup,TimeOrder.prepare id (boundaries owner bookings)⟩

theorem auditIndex_lookup (tick : Nat) :
    (auditIndex owner bookings).lookup tick = activeAt owner bookings tick := rfl

namespace AuditIndex

private def seek (fail inside : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | x :: xs => if inside x then
      if fail x then some x else seek fail inside xs
    else none

private theorem seek_first (fail inside : Nat → Bool)
    (closed : ∀ u t, u ≤ t → inside t → inside u) (xs : List Nat)
    (ordered : xs.Pairwise fun x y => x ≤ y) :
    FirstAt (fun t => t ∈ xs ∧ inside t ∧ fail t) (seek fail inside xs) := by
  induction xs with
  | nil => simp [seek,FirstAt]
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ordered
    rw [seek]
    split
    · rename_i on
      split
      · rename_i hit
        refine ⟨⟨List.mem_cons_self,on,hit⟩,?_⟩
        rintro t lt ⟨mem,_⟩
        rcases List.mem_cons.mp mem with eq | m
        · cases eq; exact Nat.lt_irrefl _ lt
        exact Nat.not_le.mpr lt (le _ m)
      · rename_i miss
        exact (ih tail).congr (by intro t; simp; grind)
    · rename_i off
      rintro t ⟨mem,on,_⟩
      rcases List.mem_cons.mp mem with eq | m
      · cases eq; exact off on
      exact off (closed _ _ (le _ m) on)

variable (idx : AuditIndex T) (ok : List T → Bool)

private def scan (start : Nat) (inside : Nat → Bool) :=
  if ok (idx.lookup start) then
    seek (fun t => !ok (idx.lookup t)) inside (idx.changes.lookup start).remaining
  else some start

private theorem scan_first (start : Nat) (inside : Nat → Bool) (initial : inside start)
    (closed : ∀ u t, u ≤ t → inside t → inside u) :
    FirstAt (fun t => start ≤ t ∧ inside t ∧ ok (activeAt owner bookings t) = false)
      ((auditIndex owner bookings).scan ok start inside) := by
  rw [scan,auditIndex_lookup]
  split
  · rename_i passed
    apply firstFailure_of_boundaries owner bookings ok start inside closed passed
    unfold auditIndex
    simp only [TimeOrder.prepare_eq,lookup_index]
    apply (seek_first _ _ closed _ ((TimeOrder.sort_ordered id _).filter _)).congr
    intro t
    simp [and_assoc]
  · rename_i bad
    exact ⟨⟨Nat.le_refl _,initial,by simpa using bad⟩,fun t lt h => Nat.not_le.mpr lt h.1⟩

/-- Seek to the cut, then visit later changes until the first failure. -/
def firstFailureAfter? (cut : Nat) := idx.scan ok cut (fun _ => true)

/-- Check the start and changes strictly before the stop. Return an absolute tick. -/
def firstFailureDuring? (w : Window) := idx.scan ok w.start (fun t => t < w.stop)

/-- Include idle time before the first booking and after the last expiry. -/
def firstFailure? := idx.firstFailureAfter? ok 0

end AuditIndex

variable (ok : List T → Bool)

theorem auditIndex_firstFailureAfter (cut : Nat) :
    (auditIndex owner bookings).firstFailureAfter? ok cut =
      firstFailureAfter? owner bookings ok cut :=
  ((AuditIndex.scan_first owner bookings ok cut (fun _ => true) rfl (by simp)).congr
    (Q := fun t => cut ≤ t ∧ ok (activeAt owner bookings t) = false) (by simp)).unique
    (firstFailureAfter_first owner bookings ok cut)

theorem auditIndex_firstFailureDuring (w : Window) :
    (auditIndex owner bookings).firstFailureDuring? ok w =
      firstFailureDuring? owner bookings ok w :=
  ((AuditIndex.scan_first owner bookings ok w.start (fun t => t < w.stop) (by simp [w.ordered])
    (by simp; intros; omega)).congr
      (Q := fun t => w.active t ∧ ok (activeAt owner bookings t) = false)
      (by simp [Window.active,and_assoc])).unique (firstFailureDuring_first owner bookings ok w)

theorem auditIndex_firstFailure :
    (auditIndex owner bookings).firstFailure? ok = firstFailure? owner bookings ok := by
  rw [AuditIndex.firstFailure?,auditIndex_firstFailureAfter,firstFailure_eq_after]

end Gamelib.Capacity
