import Gamelib.Time.Spacetime.Basic

namespace Gamelib

/-- The first hold fires after a positive delay. No period means one hold per press. -/
structure Hold where
  delay : Nat
  period : Option {n : Nat // 0 < n} := none
  positive : 0 < delay := by decide
  deriving Repr, DecidableEq

namespace Hold

/-- Completed segments of a hold indicator, capped at the first deadline. -/
def filled (h : Hold) (segments elapsed : Nat) :=
  min segments (elapsed * segments / h.delay)

theorem filled_iff (h : Hold) (segments elapsed count : Nat) :
    count ≤ h.filled segments elapsed ↔
      count ≤ segments ∧ count * h.delay ≤ elapsed * segments := by
  rw [← Nat.le_div_iff_mul_le h.positive]
  unfold filled
  omega

theorem filled_lt (h : Hold) {segments elapsed : Nat} (pos : 0 < segments)
    (early : elapsed < h.delay) : h.filled segments elapsed < segments := by
  rw [← Nat.not_le,filled_iff,Nat.mul_comm segments]
  have := Nat.mul_lt_mul_of_pos_right early pos
  omega

/-- First elapsed tick for another segment or the first confirmation.
With no visible segments, wake only at the deadline. -/
def nextSample (h : Hold) (segments elapsed : Nat) :=
  if segments = 0 then h.delay else
    min h.delay (((h.filled segments elapsed + 1) * h.delay + segments - 1) / segments)

theorem nextSample_le_iff (h : Hold) (segments elapsed t : Nat) :
    h.nextSample segments elapsed ≤ t ↔
      h.delay ≤ t ∨ h.filled segments elapsed < h.filled segments t := by
  unfold nextSample
  split
  · subst segments
    simp [filled]
  · rename_i nz
    have pos : 0 < segments := by omega
    rw [show ∀ a b : Nat, min a b ≤ t ↔ a ≤ t ∨ b ≤ t by intros; omega,
      ← Nat.lt_succ_iff (m := _ / segments),
      Nat.div_lt_iff_lt_mul pos,Nat.succ_mul t segments]
    by_cases done : h.delay ≤ t
    · exact iff_of_true (.inl done) (.inl done)
    · rw [Nat.lt_iff_add_one_le (m := h.filled segments elapsed),filled_iff]
      have bound (k : Nat) (le : k * h.delay ≤ t * segments) : k ≤ segments := by
        apply Nat.le_of_mul_le_mul_right _ h.positive
        rw [Nat.mul_comm segments]
        exact Nat.le_trans le (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_not_le done)))
      specialize bound (h.filled segments elapsed + 1)
      omega

theorem nextSample_bounds (h : Hold) (segments elapsed : Nat) (early : elapsed < h.delay) :
    elapsed < h.nextSample segments elapsed ∧ h.nextSample segments elapsed ≤ h.delay := by
  rw [← Nat.not_le, nextSample_le_iff, nextSample_le_iff]
  omega

inductive Gesture where
  | tap | hold | again
  deriving Repr, DecidableEq

variable (rule : Hold)

/-- Number of scheduled hold and repeat events up to and including the given tick. -/
def count (start t : Nat) :=
  if start + rule.delay ≤ t then
    match rule.period with
    | none => 1
    | some p => 1 + (t - (start + rule.delay)) / p.val
  else 0

theorem count_mono (start : Nat) {a b : Nat} (le : a ≤ b) :
    rule.count start a ≤ rule.count start b := by
  unfold count
  split
  · rename_i h
    rw [ite_eq_left (Nat.le_trans h le)]
    cases rule.period with
    | none => exact Nat.le_refl _
    | some p => exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right le _)) _
  · exact Nat.zero_le _

theorem count_eq_zero (start t : Nat) :
    rule.count start t = 0 ↔ t < start + rule.delay := by
  unfold count
  split <;> cases rule.period <;> simp <;> omega

/-- Index zero denotes the hold. Later indices require a repeat period. -/
def deadline (start i : Nat) :=
  start + rule.delay + i * (rule.period.map Subtype.val).getD 0

theorem lt_count (start i t : Nat) :
    i < rule.count start t ↔
      (i = 0 ∨ rule.period.isSome) ∧ rule.deadline start i ≤ t := by
  unfold count deadline
  cases rule.period with
  | none => simp; split <;> omega
  | some p =>
    simp only [Option.isSome_some,or_true,true_and,Option.map_some,Option.getD_some]
    split
    · rw [Nat.add_comm 1,Nat.lt_succ_iff,Nat.le_div_iff_mul_le p.property]
      omega
    · omega

/-- Emit only the events in (fromTick, toTick]. Work is proportional to the
number of newly due events, independent of the duration already processed. -/
def between (start fromTick toTick : Nat) : Timeline Nat Gesture :=
  let first := rule.count start fromTick
  (List.range' first (rule.count start toTick - first)).map fun i =>
    ⟨rule.deadline start i,if i = 0 then .hold else .again⟩

theorem between_append (start : Nat) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    rule.between start a b ++ rule.between start b c = rule.between start a c := by
  have hab := rule.count_mono start ab
  have hbc := rule.count_mono start bc
  unfold between
  dsimp only
  rw [← List.map_append]
  congr 1
  have eq := List.range'_append_1 (s := rule.count start a)
    (m := rule.count start b - rule.count start a) (n := rule.count start c - rule.count start b)
  rw [Nat.add_sub_of_le hab,show rule.count start b - rule.count start a +
    (rule.count start c - rule.count start b) = rule.count start c - rule.count start a by omega] at eq
  exact eq

theorem mem_between {start a b : Nat} {event : Timed Nat Gesture} :
    event ∈ rule.between start a b ↔ ∃ i, (i = 0 ∨ rule.period.isSome) ∧
      a < rule.deadline start i ∧ rule.deadline start i ≤ b ∧
      event = ⟨rule.deadline start i,if i = 0 then .hold else .again⟩ := by
  simp only [between,List.mem_map,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,⟨j,lt,rfl⟩,rfl⟩
    obtain ⟨valid,last⟩ := (rule.lt_count start (rule.count start a + j) b).mp (by omega)
    refine ⟨_,valid,?_,last,rfl⟩
    exact Nat.lt_of_not_ge fun h => by
      have := (rule.lt_count start _ a).mpr ⟨valid,h⟩
      omega
  · rintro ⟨i,valid,first,last,rfl⟩
    have lt := (rule.lt_count start i b).mpr ⟨valid,last⟩
    have ge : rule.count start a ≤ i := Nat.le_of_not_gt fun h =>
      Nat.not_le_of_gt first ((rule.lt_count start i a).mp h).2
    exact ⟨i,⟨i-rule.count start a,by omega,by omega⟩,rfl⟩

end Hold
end Gamelib
