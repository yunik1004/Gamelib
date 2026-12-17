import Gamelib.Time.Voices.CapacityMatch
import Gamelib.Time.Voices.Allocation
import Gamelib.Time.Voices.Validation

/-! Recover all channel counts consistent with a policy and a recording. -/

namespace Gamelib.VoicePool

variable {I T : Type}

private def peak (trace : List (Frame T)) :=
  trace.foldl (fun n f => max n f.playing.length) 0

private theorem peak_le (trace : List (Frame T)) (k : Nat) :
    peak trace ≤ k ↔ ∀ f ∈ trace, f.playing.length ≤ k := by
  suffices ∀ n, trace.foldl (fun n f => max n f.playing.length) n ≤ k ↔
      n ≤ k ∧ ∀ f ∈ trace, f.playing.length ≤ k by simpa [peak] using this 0
  induction trace with
  | nil => simp
  | cons f fs ih => simp [ih,Nat.max_le,and_assoc]

private def fills (trace : List (Frame T)) (k : Nat) :=
  ∀ f ∈ trace, f.playing.length ≤ k ∧ (f.lost ≠ [] → f.playing.length = k)

private theorem transferFills {reference trace : List (Frame T)} {k : Nat}
    (same : SameAllocation reference trace) (ok : fills reference k) : fills trace k := by
  induction reference generalizing trace with
  | nil => cases trace <;> simp_all [SameAllocation,fills]
  | cons e es ih =>
    cases trace with
    | nil => contradiction
    | cons f fs =>
      obtain ⟨_,playing,lost,next⟩ := same
      obtain ⟨bound,full⟩ := ok e (by simp)
      unfold fills
      rw [List.forall_mem_cons]
      refine ⟨⟨playing.length_eq ▸ bound,fun loss => ?_⟩,
        ih next (fun g m => ok g (List.mem_cons_of_mem _ m))⟩
      rw [← playing.length_eq]
      apply full
      intro h
      rw [h] at lost
      exact loss lost.symm.eq_nil

-- When the recording has no losses and fits in k channels, both policies
-- keep exactly the same voices, regardless of the order in each frame.
private theorem noLossMatch {vs active other : List (Voice T)} {ts : List Nat}
    {reference trace : List (Frame T)} {k : Nat}
    (left : Follows vs active ts reference) (right : Follows vs other ts trace)
    (prev : active.Perm other) (full : fills reference k)
    (fits : ∀ f ∈ trace, f.playing.length ≤ k) (clean : ∀ f ∈ trace, f.lost = []) :
    SameAllocation reference trace := by
  induction left generalizing other trace with
  | nil => cases right; trivial
  | @cons active t ts playing lost rest account tail ih =>
    cases right with
    | @cons _ _ _ now dropped fs seen next =>
      have empty : dropped = [] := clean _ List.mem_cons_self
      subst dropped
      rw [List.append_nil] at seen
      have perm := (account.trans ((prev.filter _).append (List.Perm.refl _))).trans seen.symm
      have len := perm.length_eq
      rw [List.length_append] at len
      have limit : now.length ≤ k := fits _ List.mem_cons_self
      have force : lost ≠ [] → playing.length = k := (full _ List.mem_cons_self).2
      have none : lost = [] := by
        by_cases h : lost = []
        · exact h
        have := force h
        exact List.length_eq_zero_iff.mp (by omega)
      subst lost
      rw [List.append_nil] at perm
      exact ⟨rfl,perm,.nil,ih next perm
        (fun f m => full f (List.mem_cons_of_mem _ m))
        (fun f m => fits f (List.mem_cons_of_mem _ m))
        (fun f m => clean f (List.mem_cons_of_mem _ m))⟩

namespace Allocation
variable (rule : Allocation T) [DecidableEq I] (bus : I) (bookings : List (Booking I T))
  (trace : List (Frame T))

private theorem replay {k n : Nat}
    (same : SameAllocation (rule.frames (prepare bus bookings) k) trace)
    (fits : peak trace ≤ n) (clean : ∀ f ∈ trace, f.lost = []) :
    SameAllocation (rule.frames (prepare bus bookings) n) trace :=
  noLossMatch (rule.follows_frames bus bookings n)
    (same.follows (rule.follows_frames bus bookings k)) .nil
    (fun _ m => rule.frame_capacity bus bookings n m) ((peak_le trace n).mp fits) clean

private def estimate (fs : List (Frame T)) (n : Nat) : CapacityMatch :=
  if fs.all (fun f => f.lost.isEmpty) then .atLeast n else .exact n

private theorem compatible (k : Nat) :
    SameAllocation (rule.frames (prepare bus bookings) k) trace ↔
      SameAllocation (rule.frames (prepare bus bookings) (peak trace)) trace ∧
        (estimate trace (peak trace)).accepts k := by
  have bound (n : Nat) (ok : SameAllocation (rule.frames (prepare bus bookings) n) trace) :
      fills trace n := transferFills ok (fun _ m => rule.frame_capacity bus bookings n m)
  by_cases clean : ∀ f ∈ trace, f.lost = []
  · have eq : estimate trace (peak trace) = .atLeast (peak trace) := by
      simpa [estimate,List.all_eq_true] using clean
    rw [eq,CapacityMatch.accepts,decide_eq_true_eq]
    exact ⟨fun ok => ⟨rule.replay bus bookings trace ok (Nat.le_refl _) clean,
      (peak_le trace k).mpr (fun f m => (bound k ok f m).1)⟩,
      fun ⟨ok,le⟩ => rule.replay bus bookings trace ok le clean⟩
  · have eq : estimate trace (peak trace) = .exact (peak trace) := by
      simp [estimate,List.all_eq_true,clean]
    rw [eq,CapacityMatch.accepts,beq_iff_eq]
    constructor
    · intro ok
      have cap := bound k ok
      have le := (peak_le trace k).mpr (fun f m => (cap f m).1)
      have ge : k ≤ peak trace := by
        apply Nat.le_of_not_gt
        intro lt
        apply clean
        intro f m
        by_cases loss : f.lost = []
        · exact loss
        have := (peak_le trace _).mp (Nat.le_refl _) f m
        have := (cap f m).2 loss
        omega
      have same := Nat.le_antisymm ge le
      exact ⟨same ▸ ok,same⟩
    · rintro ⟨ok,rfl⟩
      exact ok

/-- Replay once at the largest recorded playing count. Return every compatible
capacity or the first mismatch at that count. An empty recording on an empty
bus accepts every capacity, including zero. -/
def inferCapacity [DecidableEq T] : Except AllocationIssue CapacityMatch :=
  let n := peak trace
  match allocationIssue (rule.frames (prepare bus bookings) n) trace with
  | some issue => .error issue
  | none => .ok (estimate trace n)

/-- An error excludes every capacity. Success describes exactly the capacities
that reproduce the recorded survivors and losses at every start tick. -/
theorem inferCapacity_spec [DecidableEq T] :
    match rule.inferCapacity bus bookings trace with
    | .error _ => ∀ k, ¬ SameAllocation (rule.frames (prepare bus bookings) k) trace
    | .ok result => ∀ k, result.accepts k ↔
        SameAllocation (rule.frames (prepare bus bookings) k) trace := by
  unfold inferCapacity
  dsimp only
  cases h : allocationIssue (rule.frames (prepare bus bookings) (peak trace)) trace with
  | none =>
    have ok := (allocationIssue_eq_none_iff ..).mp h
    intro k
    rw [rule.compatible bus bookings trace k,and_iff_right ok]
  | some issue =>
    intro k ok
    have same := ((rule.compatible bus bookings trace k).mp ok).1
    have := (allocationIssue_eq_none_iff ..).mpr same
    simp [h] at this

/-- Use with CapacityMatch.shared_accepts to check one pool size across recordings. -/
theorem inferCapacity_accepts [DecidableEq T] (k : Nat) :
    (rule.inferCapacity bus bookings trace).toOption.any (·.accepts k) ↔
      SameAllocation (rule.frames (prepare bus bookings) k) trace := by
  have spec := rule.inferCapacity_spec bus bookings trace
  cases h : rule.inferCapacity bus bookings trace with
  | error e =>
    rw [h] at spec
    exact iff_of_false (by simp [Except.toOption]) (spec k)
  | ok r =>
    rw [h] at spec
    exact spec k

end Allocation
end Gamelib.VoicePool
