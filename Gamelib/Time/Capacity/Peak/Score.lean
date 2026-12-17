import Gamelib.Time.Capacity.Audit
import Gamelib.Time.Capacity.Calendar
import Gamelib.Time.Capacity.Peak.Selection
import Gamelib.Core.History

namespace Gamelib

namespace Capacity
variable {T : Type} (c : Capacity T)
variable {I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

@[noinline] private def peakIndexed (idx : BookingIndex T) (cuts : List Nat)
    (score : List T → Nat) :=
  let value := fun t => score (idx.lookup t)
  earliestMaxBy value 0 cuts

/-- Earliest peak tick and score. Check tick zero and every start and stop. -/
def peakPointBy (score : List T → Nat) :=
  peakIndexed (index owner bookings) (boundaries owner bookings) score

/-- First maximum of a score that depends only on the active tasks.
Check zero and every boundary, including stops where the score may rise. -/
def peakTimeBy (score : List T → Nat) :=
  (peakPointBy owner bookings score).1

def peakBy (score : List T → Nat) :=
  score (activeAt owner bookings (peakTimeBy owner bookings score))

theorem peakPointBy_eq (score : List T → Nat) :
    peakPointBy owner bookings score =
      (peakTimeBy owner bookings score,peakBy owner bookings score) := by
  let value := fun t => score (activeAt owner bookings t)
  exact Prod.ext rfl (earliestMaxBy_spec value 0 (boundaries owner bookings)).2.1.symm

private def peakScore (score : List T → Nat) := (peakPointBy owner bookings score).2

@[csimp] private theorem peakBy_fast : @peakBy = @peakScore := by
  funext T I inst owner bookings score
  rw [peakScore,peakPointBy_eq]

theorem peakBy_spec (score : List T → Nat) (t : Nat) :
    score (activeAt owner bookings t) ≤ peakBy owner bookings score ∧
    (score (activeAt owner bookings t) = peakBy owner bookings score →
      peakTimeBy owner bookings score ≤ t) := by
  obtain ⟨u,mem,le,stable⟩ := boundaryRepresentative (0 :: boundaries owner bookings) t
    ⟨0,by simp,Nat.zero_le _⟩
  rw [activeAt_stable owner bookings (fun n hn => stable n (List.mem_cons_of_mem _ hn))]
  let value := fun t => score (activeAt owner bookings t)
  have h := (earliestMaxBy_spec value 0 (boundaries owner bookings)).2.2 u mem
  exact ⟨h.1,fun same => Nat.le_trans (h.2 same) le⟩

theorem sharedPeak_le_iff [DecidableEq T] :
    peakBy owner bookings c.sharedLoad ≤ c.limit ↔
      ∀ t, c.sharedLoad (activeAt owner bookings t) ≤ c.limit :=
  ⟨fun ok t => Nat.le_trans (peakBy_spec owner bookings c.sharedLoad t).1 ok,
    fun ok => ok (peakTimeBy owner bookings c.sharedLoad)⟩

section Audit
variable (ok : List T → Bool)

private def failure (xs : List T) : Nat :=
  if ok xs then 0 else 1

/-- Check the entire timeline, including idle ticks before and after bookings. -/
def firstFailure? : Option Nat :=
  let t := peakTimeBy owner bookings (failure ok)
  if ok (activeAt owner bookings t) then none else some t

theorem firstFailure_spec :
    match firstFailure? owner bookings ok with
    | none => ∀ t, ok (activeAt owner bookings t) = true
    | some t => ok (activeAt owner bookings t) = false ∧ ∀ u < t, ok (activeAt owner bookings u) = true := by
  let t := peakTimeBy owner bookings (failure ok)
  have peak (u : Nat) :
      (if ok (activeAt owner bookings u) then 0 else 1 : Nat) ≤
        (if ok (activeAt owner bookings t) then 0 else 1 : Nat) ∧
      ((if ok (activeAt owner bookings u) then 0 else 1 : Nat) =
        (if ok (activeAt owner bookings t) then 0 else 1 : Nat) → t ≤ u) :=
    peakBy_spec owner bookings (failure ok) u
  unfold firstFailure?
  change match (if ok (activeAt owner bookings t) then none else some t) with
    | none => ∀ u, ok (activeAt owner bookings u) = true
    | some u => ok (activeAt owner bookings u) = false ∧ ∀ v < u, ok (activeAt owner bookings v) = true
  cases h : ok (activeAt owner bookings t) with
  | true =>
    simp only [ite_true]
    intro u
    have := (peak u).1
    simpa [h] using this
  | false =>
    simp only [Bool.false_eq_true,ite_false,h,true_and]
    intro u lt
    have := (peak u).2
    cases hu : ok (activeAt owner bookings u)
    · exact False.elim (Nat.not_le.mpr lt (this (by simp [h,hu])))
    · rfl

/-- First failing tick, including idle periods and the final expiry. -/
theorem firstFailure_first :
    FirstAt (fun t => ok (activeAt owner bookings t) = false) (firstFailure? owner bookings ok) := by
  have spec := firstFailure_spec owner bookings ok
  cases h : firstFailure? owner bookings ok <;> rw [h] at spec <;>
    simpa [FirstAt] using spec

/-- Compiled checks skip boundaries at or after the earliest known failure. -/
theorem firstFailure_eq_after :
    firstFailure? owner bookings ok = firstFailureAfter? owner bookings ok 0 :=
  (firstFailure_first owner bookings ok).unique
    ((firstFailureAfter_first owner bookings ok 0).congr (by simp))

private def fromZero := firstFailureAfter? owner bookings ok 0

@[csimp] private theorem firstFailure_fast : @firstFailure? = @fromZero := by
  funext T I inst owner bookings ok
  exact firstFailure_eq_after owner bookings ok

end Audit

end Capacity
end Gamelib
