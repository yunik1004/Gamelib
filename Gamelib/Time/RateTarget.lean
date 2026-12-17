import Gamelib.Time.Capacity.Integral
import Gamelib.Time.RateTarget.Basic

/-! Search for the first qualifying state across changes in active bookings. -/

namespace Gamelib.Capacity

private theorem join {P A B : Nat → Prop} {span : Nat} {early later : Option Nat}
    (first : FirstAt A early) (next : FirstAt B later)
    (line : ∀ d ≤ span, P d ↔ A d) (rest : ∀ d, P (span+d) ↔ B d) :
    FirstAt P (if early.any (· ≤ span) then early else later.map (span + ·)) := by
  split
  · rename_i yes
    cases early with
    | none => simp at yes
    | some d =>
      simp at yes
      exact ⟨(line d yes).mpr first.1,fun k lt h => first.2 k lt ((line k (by omega)).mp h)⟩
  · rename_i no
    have below (d : Nat) (le : d ≤ span) : ¬P d := by
      rw [line d le]
      cases early with
      | none => exact first d
      | some u =>
        simp at no
        exact first.2 d (by omega)
    have lift (d : Nat) (hit : P d) : B (d-span) := by
      have late : ¬ d ≤ span := fun le => below d le hit
      exact (rest _).mp (by rw [show span + (d-span) = d by omega]; exact hit)
    cases later with
    | none => exact fun d h => next _ (lift d h)
    | some u =>
      refine ⟨(rest u).mpr next.1,fun d lt h => ?_⟩
      change d < span + u at lt
      by_cases le : d ≤ span
      · exact below d le h
      exact next.2 _ (by omega : d-span < u) (lift d h)

variable {I T : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

section Search
variable {S : Type} (step : S → List T → Nat → S) (wait : S → List T → Option Nat)

private def seek (idx : BookingIndex T) (start : Nat) (s : S) : List Nat → Option Nat
  | [] => wait s (idx.lookup start)
  | n :: ns =>
    let span := n - start
    let xs := idx.lookup start
    let hit := wait s xs
    if hit.any (· ≤ span) then hit
    else (seek idx n (step s xs span) ns).map (span + ·)

/-- Search successive spans using a solver for a constant active list. -/
def firstState? (start : Nat) (s : S) :=
  let cuts := (boundaries owner bookings).filter (start < ·)
  seek step wait (index owner bookings) start s (cuts.mergeSort (· ≤ ·))

variable (P : S → Prop) (zero : ∀ s xs, step s xs 0 = s)
  (succ : ∀ s xs d, step s xs (d+1) = step (step s xs d) xs 1)
  (solve : ∀ s xs, FirstAt (fun d => P (step s xs d)) (wait s xs))
include zero succ solve

private theorem seek_spec (cuts : List Nat) (start : Nat) (s : S)
    (sorted : cuts.Pairwise (· ≤ ·))
    (after : ∀ n ∈ cuts, start ≤ n)
    (covers : ∀ n ∈ boundaries owner bookings, start < n → n ∈ cuts) :
    FirstAt (fun d => P (foldSpans owner bookings step start d s))
      (seek step wait (index owner bookings) start s cuts) := by
  induction cuts generalizing start s with
  | nil =>
    rw [seek,lookup_index]
    apply (solve s _).congr
    intro d
    rw [foldSpans_constant]
    intro n m lt
    exact False.elim (List.not_mem_nil (covers n m lt))
  | cons n ns ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have le := after n (by simp)
    have next : ∀ k ∈ boundaries owner bookings, n < k → k ∈ ns := by
      intro k m lt
      exact (List.mem_cons.mp (covers k m (by omega))).resolve_left (by omega)
    have linear (d : Nat) (hd : d ≤ n-start) :
        foldSpans owner bookings step start d s =
          step s (activeAt owner bookings start) d := by
      apply foldSpans_constant
      intro k m lt
      rcases List.mem_cons.mp (covers k m lt) with rfl | mem
      · omega
      · have := head k mem
        omega
    rw [seek,lookup_index]
    apply join (solve s _) (ih n _ tail head next)
    · intro d hd
      rw [linear d hd]
    · intro d
      rw [foldSpans_add owner bookings step zero succ,linear _ (Nat.le_refl _),
        show start + (n-start) = n by omega]

theorem firstState_spec (start : Nat) (s : S) :
    FirstAt (fun d => P (foldSpans owner bookings step start d s))
      (firstState? owner bookings step wait start s) := by
  apply seek_spec owner bookings step wait P zero succ solve
  · exact (List.pairwise_mergeSort (le := fun x y : Nat => x ≤ y)
      (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)
  · intro n m
    simp at m
    omega
  · intro n m lt
    simp [m,lt]

end Search

variable (rate : List T → Rat)

theorem integralRatOn_split (start a b : Nat) :
    integralRatOn owner bookings start (a+b) rate =
      integralRatOn owner bookings start a rate +
      integralRatOn owner bookings (start+a) b rate := by
  simp only [integralRatOn_eq,← List.range'_append,Nat.one_mul,List.map_append,List.sum_append]

/-- Earliest elapsed tick count reaching a cumulative target, even with signed rates. -/
def firstTotal? (start : Nat) (goal : Rat) :=
  firstState? owner bookings (fun x xs d => x + (d : Rat) * rate xs)
    (fun x xs => delay? (rate xs) (goal-x)) start 0

theorem firstTotal_spec (start : Nat) (goal : Rat) :
    FirstTotal (fun d => integralRatOn owner bookings start d rate) goal
      (firstTotal? owner bookings rate start goal) := by
  apply firstTotal_iff.mpr
  apply firstState_spec owner bookings _ _ (fun x => goal ≤ x)
  · simp [Rat.add_zero]
  · simp [Rat.add_mul,Rat.add_assoc]
  · intro x xs
    exact (delay_first _ _).congr (by intro d; grind)

end Gamelib.Capacity
