import Gamelib.Presentation.Feedback.Rules
import Gamelib.Time.Capacity.Excess

/-! Measure concurrent cue demand, overloads and required capacity. -/

namespace Gamelib

/-- One pool of concurrent resources. Duration zero skips a cue in this pool. -/
structure CuePool (E C I : Type) where
  capacity : Capacity (Cue E C I)
  duration : Cue E C I → Nat

variable {E C I : Type}

namespace CuePool

variable (pool : CuePool E C I) (trace : Timeline Nat (Cue E C I))

/-- Reserve the half-open interval starting at each cue. Keep repeated occurrences. -/
def bookings : List (Booking Unit (Cue E C I)) :=
  trace.filterMap fun x =>
    match pool.duration x.event with
    | 0 => none
    | n+1 => some ⟨(),x.event,⟨x.atTime,x.atTime+(n+1),by omega⟩⟩

def loadAt (t : Nat) := pool.capacity.loadAt () (pool.bookings trace) t

/-- Each occurrence contributes its cost from its start until its exclusive end. -/
theorem loadAt_eq (t : Nat) :
    pool.loadAt trace t = (trace.map fun x =>
      if x.atTime ≤ t ∧ t < x.atTime + pool.duration x.event
      then pool.capacity.cost x.event else 0).sum := by
  unfold loadAt Capacity.loadAt Capacity.load Capacity.activeAt bookings
  induction trace with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases h : pool.duration x.event with
    | zero => simpa [show ¬ (x.atTime ≤ t ∧ t < x.atTime) by omega] using ih
    | succ n =>
      by_cases active : x.atTime ≤ t ∧ t < x.atTime + (n+1)
      · simp [Window.active,active.1,active.2] at ih ⊢; exact ih
      · simp [Window.active,active] at ih ⊢; exact ih

def fits := decide (pool.capacity.peak () (pool.bookings trace) ≤ pool.capacity.limit)

theorem fits_iff : pool.fits trace ↔ ∀ t, pool.loadAt trace t ≤ pool.capacity.limit := by
  rw [fits,decide_eq_true_eq,Capacity.peak_le_iff_forall]
  rfl

theorem loadAt_sublist {xs ys : Timeline Nat (Cue E C I)} (sub : xs.Sublist ys) (t : Nat) :
    pool.loadAt xs t ≤ pool.loadAt ys t :=
  pool.capacity.loadAt_sublist () (sub.filterMap _) t

theorem fits_sublist {xs ys : Timeline Nat (Cue E C I)} (sub : xs.Sublist ys)
    (ok : pool.fits ys) : pool.fits xs :=
  (pool.fits_iff xs).mpr fun t =>
    Nat.le_trans (pool.loadAt_sublist sub t) ((pool.fits_iff ys).mp ok t)

/-- Maximum concurrent cost, independent of the configured limit. -/
def peak := pool.capacity.peak () (pool.bookings trace)

def withLimit (n : Nat) : CuePool E C I :=
  { pool with capacity := { pool.capacity with limit := n } }

theorem peak_le_iff (n : Nat) :
    pool.peak trace ≤ n ↔ ∀ t, pool.loadAt trace t ≤ n :=
  pool.capacity.peak_le_iff_forall () (pool.bookings trace) n

theorem fits_withLimit (n : Nat) :
    (pool.withLimit n).fits trace ↔ pool.peak trace ≤ n := by
  rw [fits_iff,peak_le_iff]
  rfl

theorem peak_sublist {xs ys : Timeline Nat (Cue E C I)} (sub : xs.Sublist ys) :
    pool.peak xs ≤ pool.peak ys :=
  pool.capacity.peak_sublist () (sub.filterMap _)

/-- Additional capacity needed to play all occurrences in the recording. -/
def increase := pool.peak trace - pool.capacity.limit

def expand (n : Nat) := pool.withLimit (pool.capacity.limit + n)

theorem fits_expand (n : Nat) :
    (pool.expand n).fits trace ↔ pool.increase trace ≤ n := by
  rw [expand,fits_withLimit,increase]
  omega

theorem increase_sublist {xs ys : Timeline Nat (Cue E C I)} (sub : xs.Sublist ys) :
    pool.increase xs ≤ pool.increase ys :=
  Nat.sub_le_sub_right (pool.peak_sublist sub) _

/-- Earliest overload across the entire playback, including tails past the last trigger. -/
def firstOverload? :=
  pool.capacity.firstOverload? () (pool.bookings trace)

theorem firstOverload_spec :
    match pool.firstOverload? trace with
    | none => pool.fits trace
    | some t => pool.capacity.limit < pool.loadAt trace t ∧
        ∀ u < t, pool.loadAt trace u ≤ pool.capacity.limit := by
  have h := pool.capacity.firstOverload_spec () (pool.bookings trace)
  unfold firstOverload?
  split <;> rename_i eq <;> rw [eq] at h
  · exact (pool.fits_iff trace).mpr h
  · exact h

end CuePool

/-- A recording check that remains true after removing any occurrences. -/
structure CueConstraint (E C I : Type) where
  test : Timeline Nat (Cue E C I) → Bool
  down : ∀ {xs ys}, xs.Sublist ys → test ys → test xs

def CueConstraint.pools (limits : List (CuePool E C I)) : CueConstraint E C I where
  test xs := limits.all (·.fits xs)
  down sub ok := List.all_eq_true.mpr fun p m =>
    p.fits_sublist sub (List.all_eq_true.mp ok p m)

end Gamelib
