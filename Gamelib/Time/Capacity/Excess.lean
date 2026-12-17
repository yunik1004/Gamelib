import Gamelib.Time.Capacity.Peak.After
import Gamelib.Time.Capacity.Peak.Score
import Gamelib.Time.Capacity.Peak.Window

/-! Find the first strict excess and its load without enumerating ticks. -/

namespace Gamelib.Capacity

variable {T I : Type} [DecidableEq I] (c : Capacity T) (owner : I)
  (bookings : List (Booking I T))

/-- Earliest tick at or after the cut with demand above the supplied limit,
paired with its load. A booking already active at the cut counts immediately. -/
def firstExcessAfter (cut limit : Nat) : Option (Nat × Nat) :=
  let initial := c.loadAt owner bookings cut
  if limit < initial then some (cut,initial)
  else (c.profile owner bookings).find? fun row => cut < row.1 && limit < row.2

private theorem excess_row {cut limit t : Nat} (after : cut ≤ t)
    (ok : c.loadAt owner bookings cut ≤ limit) (high : limit < c.loadAt owner bookings t) :
    ∃ row ∈ c.profile owner bookings, cut < row.1 ∧ row.1 ≤ t ∧ limit < row.2 := by
  obtain ⟨u,mem,le,stable⟩ := boundaryRepresentative (cut :: boundaries owner bookings) t
    ⟨cut,by simp,after⟩
  have same : c.loadAt owner bookings t = c.loadAt owner bookings u := by
    unfold loadAt
    rw [activeAt_stable owner bookings (fun n hn => stable n (List.mem_cons_of_mem _ hn))]
  have start := (stable cut (by simp)).mp after
  have ne : u ≠ cut := by rintro rfl; omega
  have edge := (List.mem_cons.mp mem).resolve_left ne
  exact ⟨(u,_),(c.mem_profile owner bookings u _).mpr ⟨edge,rfl⟩,
    Nat.lt_of_le_of_ne start (Ne.symm ne),le,same ▸ high⟩

theorem firstExcessAfter_spec (cut limit : Nat) :
    match c.firstExcessAfter owner bookings cut limit with
    | none => ∀ t, cut ≤ t → c.loadAt owner bookings t ≤ limit
    | some (t,v) => cut ≤ t ∧ v = c.loadAt owner bookings t ∧ limit < v ∧
        ∀ u < t, cut ≤ u → c.loadAt owner bookings u ≤ limit := by
  unfold firstExcessAfter
  dsimp only
  by_cases high : limit < c.loadAt owner bookings cut
  · rw [ite_eq_left high]
    exact ⟨Nat.le_refl _,rfl,high,fun u lt le => False.elim (Nat.not_le.mpr lt le)⟩
  rw [ite_eq_right high]
  have ok := Nat.le_of_not_gt high
  split
  · rename_i miss
    intro t after
    apply Nat.le_of_not_gt
    intro high
    obtain ⟨row,mem,start,_,big⟩ := c.excess_row owner bookings after ok high
    exact List.find?_eq_none.mp miss row mem (by simp [start,big])
  · rename_i t v hit
    have mem := List.mem_of_find?_eq_some hit
    obtain ⟨pass,before,rest,eq,skip⟩ := List.find?_eq_some_iff_append.mp hit
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
    refine ⟨Nat.le_of_lt pass.1,((c.mem_profile owner bookings t v).mp mem).2.symm,pass.2,?_⟩
    intro u lt after
    apply Nat.le_of_not_gt
    intro high
    obtain ⟨row,seen,start,le,big⟩ := c.excess_row owner bookings after ok high
    have order := c.profile_order owner bookings
    rw [eq] at order seen
    rcases List.mem_append.mp seen with left | right
    · simpa [start,big] using skip row left
    · rcases List.mem_cons.mp right with rfl | later
      · exact Nat.not_le.mpr lt le
      · have h : t < row.1 := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 row later
        omega

theorem firstExcessAfter_none (cut limit : Nat) :
    c.firstExcessAfter owner bookings cut limit = none ↔ c.peakAfter owner bookings cut ≤ limit := by
  rw [peakAfter_le_iff]
  have spec := c.firstExcessAfter_spec owner bookings cut limit
  cases h : c.firstExcessAfter owner bookings cut limit with
  | none => rw [h] at spec; exact iff_of_true rfl spec
  | some row =>
    obtain ⟨t,v⟩ := row
    rw [h] at spec
    obtain ⟨after,rfl,high,_⟩ := spec
    exact iff_of_false (by simp) fun ok => Nat.not_le.mpr high (ok t after)

/-- Earliest strict excess and its load in the half-open query window.
The tick uses the original clock. -/
def firstExcess (w : Window) (limit : Nat) : Option (Nat × Nat) :=
  (c.firstExcessAfter owner bookings w.start limit).filter fun row => row.1 < w.stop

theorem firstExcess_spec (w : Window) (limit : Nat) :
    match c.firstExcess owner bookings w limit with
    | none => ∀ t, w.active t → c.loadAt owner bookings t ≤ limit
    | some (t,v) => w.active t ∧ v = c.loadAt owner bookings t ∧ limit < v ∧
        ∀ u < t, w.active u → c.loadAt owner bookings u ≤ limit := by
  have spec := c.firstExcessAfter_spec owner bookings w.start limit
  unfold firstExcess
  cases h : c.firstExcessAfter owner bookings w.start limit with
  | none =>
    rw [h] at spec
    exact fun t on => spec t (by simp [Window.active] at on; exact on.1)
  | some row =>
    obtain ⟨t,v⟩ := row
    rw [h] at spec
    obtain ⟨start,rfl,high,prior⟩ := spec
    by_cases inside : t < w.stop
    · simp only [Option.filter,inside,decide_true,ite_true]
      exact ⟨by simp [Window.active,start,inside],trivial,high,
        fun u lt on => prior u lt (by simp [Window.active] at on; exact on.1)⟩
    · simp only [Option.filter,inside,decide_false,Bool.false_eq_true,ite_false]
      intro u on
      simp [Window.active] at on
      exact prior u (by omega) on.1

theorem firstExcess_none (w : Window) (limit : Nat) :
    c.firstExcess owner bookings w limit = none ↔ c.peakDuring owner bookings w ≤ limit := by
  rw [peakDuring_le_iff]
  have spec := c.firstExcess_spec owner bookings w limit
  cases h : c.firstExcess owner bookings w limit with
  | none => rw [h] at spec; exact iff_of_true rfl spec
  | some row =>
    obtain ⟨t,v⟩ := row
    rw [h] at spec
    obtain ⟨on,rfl,high,_⟩ := spec
    exact iff_of_false (by simp) fun ok => Nat.not_le.mpr high (ok t on)

/-- First tick exceeding the configured capacity, over the entire schedule. -/
def firstOverload? : Option Nat :=
  firstFailure? owner bookings fun xs => c.load xs ≤ c.limit

theorem firstOverload_spec :
    match c.firstOverload? owner bookings with
    | none => ∀ t, c.loadAt owner bookings t ≤ c.limit
    | some t => c.limit < c.loadAt owner bookings t ∧
        ∀ u < t, c.loadAt owner bookings u ≤ c.limit := by
  have h := firstFailure_spec owner bookings (fun xs => decide (c.load xs ≤ c.limit))
  unfold firstOverload?
  split <;> rename_i eq <;> rw [eq] at h <;> simpa [loadAt] using h

/-- Weighted demand needs only the load profile, even when tasks repeat. -/
theorem firstOverload_eq :
    c.firstOverload? owner bookings =
      (c.firstExcessAfter owner bookings 0 c.limit).map Prod.fst := by
  have left := c.firstOverload_spec owner bookings
  have right := c.firstExcessAfter_spec owner bookings 0 c.limit
  cases h : c.firstOverload? owner bookings <;> rw [h] at left
  · cases e : c.firstExcessAfter owner bookings 0 c.limit with
    | none => rfl
    | some row =>
      obtain ⟨t,v⟩ := row
      rw [e] at right
      obtain ⟨_,rfl,high,_⟩ := right
      exact False.elim (Nat.not_le.mpr high (left t))
  · rename_i t
    obtain ⟨high,prior⟩ := left
    cases e : c.firstExcessAfter owner bookings 0 c.limit with
    | none =>
      rw [e] at right
      exact False.elim (Nat.not_le.mpr high (right t (Nat.zero_le _)))
    | some row =>
      obtain ⟨u,v⟩ := row
      rw [e] at right
      obtain ⟨_,rfl,big,earlier⟩ := right
      have eq : t = u := Nat.le_antisymm
        (Nat.le_of_not_gt fun lt => Nat.not_le.mpr big (prior u lt))
        (Nat.le_of_not_gt fun lt => Nat.not_le.mpr high (earlier t lt (Nat.zero_le _)))
      exact congrArg some eq

private def overloadFromProfile : Option Nat :=
  (c.firstExcessAfter owner bookings 0 c.limit).map Prod.fst

@[csimp] private theorem firstOverload_fast : @firstOverload? = @overloadFromProfile := by
  funext T I inst c owner bookings
  exact c.firstOverload_eq owner bookings

theorem firstOverload_none :
    c.firstOverload? owner bookings = none ↔ c.peak owner bookings ≤ c.limit := by
  rw [peak_le_iff_forall]
  have spec := c.firstOverload_spec owner bookings
  cases h : c.firstOverload? owner bookings with
  | none => rw [h] at spec; exact iff_of_true rfl spec
  | some t =>
    rw [h] at spec
    exact iff_of_false (by simp) fun ok => Nat.not_le.mpr spec.1 (ok t)

end Gamelib.Capacity
