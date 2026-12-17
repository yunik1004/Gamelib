import Gamelib.Time.FirstAt
import Gamelib.Time.Capacity.Calendar
import Gamelib.Core.History

/-! Find the first failed check in a booking window or from a given tick onward. -/

namespace Gamelib.Capacity

-- An unsorted boundary can improve the candidate only if it comes earlier.
private def consider (p : Nat → Bool) (best : Option Nat) (t : Nat) :=
  if best.any (· ≤ t) then best else if p t then some t else best

private theorem consider_first (p : Nat → Bool) (t : Nat) {P : Nat → Prop}
    {best : Option Nat} (h : FirstAt P best) :
    FirstAt (fun u => P u ∨ (u = t ∧ p u)) (consider p best t) := by
  have one : FirstAt (fun u => u = t ∧ p u) (if p t then some t else none) := by
    cases e : p t <;> simp [FirstAt,e] <;> grind
  have eq : consider p best t = Option.merge min best (if p t then some t else none) := by
    cases best <;> cases e : p t <;> simp [consider,e,Option.merge,Nat.min_def] <;> split <;> rfl
  rw [eq]
  exact h.merge one

private theorem find_first (p : Nat → Bool) (xs : List Nat) :
    FirstAt (fun t => t ∈ xs ∧ p t) (xs.foldl (consider p) none) := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => simp [FirstAt]
  | cons x xs ih =>
    rw [List.reverse_cons]
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (consider_first p x ih).congr (by intro t; simp; grind)

variable {T I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))
  (ok : List T → Bool)

@[noinline] private def search (idx : BookingIndex T) (check : List T → Bool) (cuts : List Nat) :=
  cuts.foldl (consider fun t => !check (idx.lookup t)) none

private def scan (start : Nat) (inside : Nat → Bool) :=
  if ok (activeAt owner bookings start) then
    let cuts := (boundaries owner bookings).filter fun t => start < t && inside t
    if cuts.isEmpty then none else search (index owner bookings) ok cuts
  else some start

/-- After a passing start, it suffices to find the earliest failing boundary
inside the interval. The upper bound may be open or unbounded. -/
theorem firstFailure_of_boundaries (start : Nat) (inside : Nat → Bool)
    (closed : ∀ u t, u ≤ t → inside t → inside u)
    (passed : ok (activeAt owner bookings start)) {result : Option Nat}
    (spec : FirstAt (fun t => t ∈ boundaries owner bookings ∧ start < t ∧ inside t ∧
      ok (activeAt owner bookings t) = false) result) :
    FirstAt (fun t => start ≤ t ∧ inside t ∧ ok (activeAt owner bookings t) = false) result := by
  have covered (t : Nat) (le : start ≤ t) (on : inside t)
      (bad : ok (activeAt owner bookings t) = false) :
      ∃ u ≤ t, u ∈ boundaries owner bookings ∧ start < u ∧ inside u ∧
        ok (activeAt owner bookings u) = false := by
    obtain ⟨u,mem,lt,stable⟩ := boundaryRepresentative (start :: boundaries owner bookings) t
      ⟨start,by simp,le⟩
    rw [activeAt_stable owner bookings (fun n hn => stable n (List.mem_cons_of_mem _ hn))] at bad
    have ne : start ≠ u := by intro eq; subst u; simp [passed] at bad
    have later := Nat.lt_of_le_of_ne ((stable start (by simp)).mp le) ne
    exact ⟨u,lt,(List.mem_cons.mp mem).resolve_left (Ne.symm ne),later,closed u t lt on,bad⟩
  cases result with
  | none =>
    rintro t ⟨le,on,bad⟩
    obtain ⟨u,_,hit⟩ := covered t le on bad
    exact spec u hit
  | some t =>
    refine ⟨⟨Nat.le_of_lt spec.1.2.1,spec.1.2.2⟩,?_⟩
    rintro v lt ⟨le,on,bad⟩
    obtain ⟨u,bound,hit⟩ := covered v le on bad
    exact spec.2 u (Nat.lt_of_le_of_lt bound lt) hit

private theorem scan_first (start : Nat) (inside : Nat → Bool) (initial : inside start)
    (closed : ∀ u t, u ≤ t → inside t → inside u) :
    FirstAt (fun t => start ≤ t ∧ inside t ∧ ok (activeAt owner bookings t) = false)
      (scan owner bookings ok start inside) := by
  unfold scan
  split
  case isFalse bad =>
    exact ⟨⟨Nat.le_refl _,initial,by simpa using bad⟩,fun t lt h => Nat.not_le.mpr lt h.1⟩
  rename_i passed
  let cuts := (boundaries owner bookings).filter fun t => start < t && inside t
  let fail := fun t => !ok (activeAt owner bookings t)
  have spec := find_first fail cuts
  have eq : (if cuts.isEmpty then none else search (index owner bookings) ok cuts) =
      cuts.foldl (consider fail) none := by
    split
    · rename_i empty
      simp [List.isEmpty_iff.mp empty]
    rfl
  change FirstAt _ (if cuts.isEmpty then none else search (index owner bookings) ok cuts)
  rw [eq]
  apply firstFailure_of_boundaries owner bookings ok start inside closed passed
  exact spec.congr (by simp [cuts,fail,and_assoc])

/-- First absolute tick at or after the cut where the active tasks fail the check. -/
def firstFailureAfter? (cut : Nat) := scan owner bookings ok cut (fun _ => true)

theorem firstFailureAfter_first (cut : Nat) :
    FirstAt (fun t => cut ≤ t ∧ ok (activeAt owner bookings t) = false)
      (firstFailureAfter? owner bookings ok cut) :=
  (scan_first owner bookings ok cut (fun _ => true) rfl (by simp)).congr (by simp)

/-- First absolute failing tick in the half-open window, including its start. -/
def firstFailureDuring? (w : Window) := scan owner bookings ok w.start (fun t => t < w.stop)

theorem firstFailureDuring_first (w : Window) :
    FirstAt (fun t => w.active t ∧ ok (activeAt owner bookings t) = false)
      (firstFailureDuring? owner bookings ok w) :=
  (scan_first owner bookings ok w.start (fun t => t < w.stop) (by simp [w.ordered])
    (by simp; intros; omega)).congr (by simp [Window.active,and_assoc])

end Gamelib.Capacity
