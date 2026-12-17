import Gamelib.Core.Foundation.Types
import Gamelib.Core.Threshold.Witness
import Gamelib.Time.Transition.Plan
import Gamelib.Time.Preparation.Bookings
import Gamelib.Time.Preparation.Planning
import Gamelib.Time.Preparation.Demand

namespace Gamelib

namespace TransitionRule

namespace Resources
variable {I K : Type} (use : Resources K) (owner : I)
variable [DecidableEq I]

variable [DecidableEq K] (scene : List (Booking I K))
  (request cut : TransitionRule) (duration : Interval Nat) (cycles : List Cycle) (lo hi hold : Nat)

variable (cost : K → Nat)

/-- Minimize the shared limit, breaking ties by cut and then request time.
The first timing solution supplies a finite upper bound for binary search. -/
def minimumLimit? : Option (Nat × Plan) := do
  let seed ← request.bufferedPlan? cut duration cycles lo hi hold
  Threshold.findWith? (fun n =>
    use.plan? owner scene ⟨n,cost⟩ request cut duration cycles lo hi hold)
    (use.requiredLimit owner scene duration cost seed)

/-- A feasible plan bounds the binary search. The budgeted planner must
choose the earliest cut and request among plans within each limit. -/
theorem minimumLimitFor_spec (valid : Plan → Prop) (seed : Plan) (ok : valid seed)
    (run : Nat → Option Plan)
    (correct : ∀ n, match run n with
      | none => ∀ p, ¬ (valid p ∧ use.requiredLimit owner scene duration cost p ≤ n)
      | some p => (valid p ∧ use.requiredLimit owner scene duration cost p ≤ n) ∧
          ∀ q, (valid q ∧ use.requiredLimit owner scene duration cost q ≤ n) →
            p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request)) :
    let need := use.requiredLimit owner scene duration cost
    match Threshold.findWith? run (need seed) with
    | none => False
    | some (n,p) => valid p ∧ need p = n ∧
        ∀ q, valid q → n ≤ need q ∧ (n = need q →
          p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request)) := by
  let need := use.requiredLimit owner scene duration cost
  let P := fun n => ∃ p, valid p ∧ need p ≤ n
  have check (n) : (run n).isSome ↔ P n := by
    have h := correct n
    cases eq : run n <;> rw [eq] at h
    · exact iff_of_false (by simp) (fun ⟨p,v⟩ => h p v)
    · exact iff_of_true rfl ⟨_,h.1⟩
  have spec := Threshold.findWith_spec P run check (by
    rintro a b ⟨p,v,le⟩ h
    exact ⟨p,v,Nat.le_trans le h⟩) (need seed)
  dsimp only
  cases hit : Threshold.findWith? run (need seed) with
  | none =>
    rw [hit] at spec
    exact spec _ (Nat.le_refl _) ⟨seed,ok,Nat.le_refl _⟩
  | some pair =>
    obtain ⟨n,p⟩ := pair
    rw [hit] at spec
    obtain ⟨found,_,_,least⟩ := spec
    have result := correct n
    rw [found] at result
    obtain ⟨v,le⟩ := result.1
    exact ⟨v,Nat.le_antisymm le (least _ ⟨p,v,Nat.le_refl _⟩),fun q vq =>
      ⟨least _ ⟨q,vq,Nat.le_refl _⟩,fun e => result.2 q ⟨vq,Nat.le_of_eq e.symm⟩⟩⟩

theorem minimumLimit_spec :
    match use.minimumLimit? owner scene request cut duration cycles lo hi hold cost with
    | none => ∀ p, ¬ request.Buffered cut duration cycles lo hi hold p
    | some (n,p) => request.Buffered cut duration cycles lo hi hold p ∧
        use.requiredLimit owner scene duration cost p = n ∧
        ∀ q, request.Buffered cut duration cycles lo hi hold q →
          n ≤ use.requiredLimit owner scene duration cost q ∧
          (n = use.requiredLimit owner scene duration cost q →
            p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request)) := by
  have timing := request.bufferedPlan_spec cut duration cycles lo hi hold
  unfold minimumLimit?
  cases eq : request.bufferedPlan? cut duration cycles lo hi hold <;> rw [eq] at timing
  · exact timing
  rename_i seed
  simp only [bind,Option.bind]
  let run := fun n => use.plan? owner scene ⟨n,cost⟩ request cut duration cycles lo hi hold
  have result := use.minimumLimitFor_spec owner scene duration cost
      (request.Buffered cut duration cycles lo hi hold) seed timing.1 run (by
    intro n
    have spec := use.plan_spec owner scene ⟨n,cost⟩ request cut duration cycles lo hi hold
    unfold run
    split <;> rename_i e <;> rw [e] at spec <;> simpa only [fits_iff_requiredLimit] using spec)
  dsimp only at result
  cases e : Threshold.findWith? run (use.requiredLimit owner scene duration cost seed) with
  | none => rw [e] at result; contradiction
  | some pair =>
    obtain ⟨n,p⟩ := pair
    rw [e] at result
    exact result

end Resources
end TransitionRule
end Gamelib
