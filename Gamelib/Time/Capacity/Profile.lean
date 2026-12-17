import Gamelib.Time.Capacity.Calendar

/-! Sweep simultaneous starts and stops to compute the load at each change. -/

namespace Gamelib.Capacity

variable {T : Type} (c : Capacity T)
variable {I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

private abbrev Delta := Nat × Int

private def events :=
  (bookings.filter (·.owner == owner)).flatMap fun b =>
    let weight : Int := c.cost b.task
    [(b.slot.start, weight), (b.slot.stop, -weight)]

private def balance (t : Nat) : List Delta → Int
  | [] => 0
  | e :: es => (if e.1 ≤ t then e.2 else 0) + balance t es

private theorem balance_perm {xs ys : List Delta} (h : xs.Perm ys) (t : Nat) :
    balance t xs = balance t ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [balance,ih]
  | swap => simp only [balance]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem balance_eq (t : Nat) :
    balance t (c.events owner bookings) = c.loadAt owner bookings t := by
  induction bookings with
  | nil => rfl
  | cons b bs ih =>
    unfold loadAt load activeAt events at *
    have := b.slot.ordered
    by_cases same : b.owner = owner
    · simp only [List.filter_cons,beq_iff_eq,same,ite_true,List.flatMap_cons,List.cons_append,
        List.nil_append,balance,ih,Bool.and_eq_true,Window.active,decide_eq_true_eq,true_and]
      by_cases start : b.slot.start ≤ t <;> by_cases stop : b.slot.stop ≤ t <;>
        simp [start,stop,show t < b.slot.stop ↔ ¬ b.slot.stop ≤ t by omega] <;> omega
    · simp [beq_eq_false_iff_ne.mpr same,ih]

private def lastAt (t : Nat) : List Delta → Bool
  | [] => true
  | e :: _ => t < e.1

private def times : List Delta → List Nat
  | [] => []
  | e :: es => if lastAt e.1 es then e.1 :: times es else times es

private def sweep (current : Int) : List Delta → List (Nat × Nat)
  | [] => []
  | e :: es =>
    let next := current + e.2
    if lastAt e.1 es then (e.1,next.toNat) :: sweep next es else sweep next es

private def sweepRev (current : Int) (acc : List (Nat × Nat)) : List Delta → List (Nat × Nat)
  | [] => acc.reverse
  | e :: es =>
    let next := current + e.2
    let acc := if lastAt e.1 es then (e.1,next.toNat) :: acc else acc
    sweepRev next acc es

private theorem sweepRev_eq (current : Int) (acc : List (Nat × Nat)) (es : List Delta) :
    sweepRev current acc es = acc.reverse ++ sweep current es := by
  induction es generalizing current acc with
  | nil => simp [sweepRev,sweep]
  | cons e es ih =>
    by_cases h : lastAt e.1 es <;> simp [sweepRev,sweep,h,ih]

private def sweepFast (current : Int) := sweepRev current []

@[csimp] private theorem sweep_fast : sweep = sweepFast := by
  funext current es
  simp [sweepFast,sweepRev_eq]

private theorem later {e : Delta} {es : List Delta}
    (sorted : (e :: es).Pairwise (fun x y => x.1 ≤ y.1)) (last : lastAt e.1 es) :
    ∀ d ∈ es, e.1 < d.1 := by
  cases es with
  | nil => simp
  | cons f fs =>
    simp [lastAt] at last
    have h := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1
    intro d mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact last
    · exact Nat.lt_of_lt_of_le last (h d m)

private theorem time_mem {es : List Delta} (sorted : es.Pairwise (fun x y => x.1 ≤ y.1))
    (t : Nat) : t ∈ times es ↔ ∃ e ∈ es, e.1 = t := by
  induction es with
  | nil => simp [times]
  | cons e es ih =>
    obtain ⟨le,s⟩ := List.pairwise_cons.mp sorted
    rw [times]
    split
    · simp [ih s,eq_comm]
    · rename_i h
      rw [ih s]
      cases es with
      | nil => simp [lastAt] at h
      | cons f fs =>
        have := le f (by simp)
        simp [lastAt] at h
        have eq : e.1 = f.1 := by omega
        simp [eq]

private theorem time_order {es : List Delta} (sorted : es.Pairwise (fun x y => x.1 ≤ y.1)) :
    (times es).Pairwise (· < ·) := by
  induction es with
  | nil => simp [times]
  | cons e es ih =>
    have s := (List.pairwise_cons.mp sorted).2
    rw [times]
    split
    · rename_i h
      refine List.pairwise_cons.mpr ⟨?_,ih s⟩
      intro t mem
      obtain ⟨d,m,rfl⟩ := (time_mem s t).mp mem
      exact later sorted h d m
    · exact ih s

private theorem sweep_eq {es : List Delta} (sorted : es.Pairwise (fun x y => x.1 ≤ y.1))
    (current : Int) :
    sweep current es = (times es).map fun t => (t,(current + balance t es).toNat) := by
  induction es generalizing current with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨le,s⟩ := List.pairwise_cons.mp sorted
    have tail : sweep (current + e.2) es =
        (times es).map fun t => (t,(current + balance t (e::es)).toNat) := by
      rw [ih s]
      apply List.map_congr_left
      intro t mem
      obtain ⟨d,m,rfl⟩ := (time_mem s t).mp mem
      simp [balance,le d m,Int.add_assoc]
    rw [sweep,times]
    split
    · rename_i h
      have zero : balance e.1 es = 0 := by
        have lt := later sorted h
        clear sorted le s ih tail h
        induction es with
        | nil => rfl
        | cons d ds ih =>
          simp [balance,Nat.not_le.mpr (lt d (by simp)),ih (fun a ha => lt a (by simp [ha]))]
      rw [List.map_cons,tail]
      simp [balance,zero]
    · exact tail

private def sortedEvents :=
  (c.events owner bookings).mergeSort fun x y => x.1 ≤ y.1

private theorem sorted_events :
    (c.sortedEvents owner bookings).Pairwise (fun x y => x.1 ≤ y.1) := by
  unfold sortedEvents
  exact (List.pairwise_mergeSort (le := fun x y : Delta => x.1 ≤ y.1)
    (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)

/-- One sample per distinct boundary, after processing all changes at that tick. -/
def profile := sweep 0 (c.sortedEvents owner bookings)

private theorem profile_eq :
    c.profile owner bookings = (times (c.sortedEvents owner bookings)).map
      fun t => (t,c.loadAt owner bookings t) := by
  rw [profile,sweep_eq (c.sorted_events owner bookings)]
  apply List.map_congr_left
  intro t _
  have perm : (c.sortedEvents owner bookings).Perm (c.events owner bookings) :=
    List.mergeSort_perm _ _
  simp [balance_perm perm,c.balance_eq]

private theorem mem_times (t : Nat) :
    t ∈ times (c.sortedEvents owner bookings) ↔ t ∈ boundaries owner bookings := by
  rw [time_mem (c.sorted_events owner bookings)]
  simp [sortedEvents,events,boundaries]
  constructor
  · grind
  · rintro ⟨b,h,eq|eq⟩
    · exact ⟨_,b,h,Or.inl ⟨eq,rfl⟩⟩
    · exact ⟨_,b,h,Or.inr ⟨eq,rfl⟩⟩

theorem mem_profile (t value : Nat) :
    (t,value) ∈ c.profile owner bookings ↔
      t ∈ boundaries owner bookings ∧ c.loadAt owner bookings t = value := by
  simp [c.profile_eq,c.mem_times]
  grind

theorem profile_order :
    (c.profile owner bookings).Pairwise (fun a b => a.1 < b.1) := by
  rw [c.profile_eq,List.pairwise_map]
  exact time_order (c.sorted_events owner bookings)

end Gamelib.Capacity
