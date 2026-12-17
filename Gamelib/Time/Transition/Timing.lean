import Gamelib.Core.Foundation.Types
import Gamelib.Time.CycleIntersection
import Gamelib.Time.Transition.Basic

/-! Check a proposed request and cut without searching other times. -/

namespace Gamelib.TransitionRule

structure Plan where
  request : Nat
  cut : Nat
  deriving Repr, DecidableEq, BEq

section Preparation

variable (request cut : TransitionRule) (lead : Interval Nat)

variable (cycles : List Cycle) (lo hi : Nat)

/-- The inclusive range and recurring events constrain the actual cut.
The request can precede the range. -/
def ValidPlan (p : Plan) : Prop :=
  lo ≤ p.cut ∧ p.cut ≤ hi ∧ (∀ c ∈ cycles, c.Occurs p.cut) ∧ cut.test p.cut ∧
  request.test p.request ∧ p.request + lead.first ≤ p.cut ∧ p.cut ≤ p.request + lead.last

instance instDecidableValidPlan (p : Plan) :
    Decidable (request.ValidPlan cut lead cycles lo hi p) := by
  unfold ValidPlan
  infer_instance

end Preparation

section VariablePreparation

variable (request cut : TransitionRule) (duration : Interval Nat)
  (cycles : List Cycle) (lo hi : Nat)

/-- One request and one cut work for every possible preparation duration.
The result may wait up to `hold` ticks after it becomes ready. -/
def Buffered (hold : Nat) (p : Plan) : Prop :=
  lo ≤ p.cut ∧ p.cut ≤ hi ∧ (∀ c ∈ cycles, c.Occurs p.cut) ∧ cut.test p.cut ∧
  request.test p.request ∧ ∀ d, duration.contains d →
    p.request + d ≤ p.cut ∧ p.cut ≤ p.request + d + hold

theorem buffered_iff (hold : Nat) (p : Plan) :
    request.Buffered cut duration cycles lo hi hold p ↔
      lo ≤ p.cut ∧ p.cut ≤ hi ∧ (∀ c ∈ cycles, c.Occurs p.cut) ∧ cut.test p.cut ∧
      request.test p.request ∧ p.request + duration.last ≤ p.cut ∧
      p.cut ≤ p.request + duration.first + hold := by
  unfold Buffered
  have ord := duration.ordered
  simp only [Interval.contains]
  constructor
  · rintro ⟨a,b,on,ok,pass,ready⟩
    exact ⟨a,b,on,ok,pass,(ready duration.last ⟨ord,Nat.le_refl _⟩).1,
      (ready duration.first ⟨Nat.le_refl _,ord⟩).2⟩
  · rintro ⟨a,b,on,ok,pass,early,late⟩
    exact ⟨a,b,on,ok,pass,fun d h => by omega⟩

instance instDecidableBuffered (hold : Nat) (p : Plan) :
    Decidable (request.Buffered cut duration cycles lo hi hold p) := by
  exact decidable_of_iff _ (request.buffered_iff cut duration cycles lo hi hold p).symm

/-- Wait after preparation completes. For a valid buffered plan the completion
time never exceeds the cut. -/
def Plan.waitAfter (p : Plan) (elapsed : Nat) := p.cut - (p.request + elapsed)

section
variable {request cut duration cycles lo hi}
theorem Buffered.waitAfter {hold : Nat} {p : Plan}
    (valid : request.Buffered cut duration cycles lo hi hold p) {elapsed : Nat}
    (inside : duration.contains elapsed) :
    p.request + elapsed + p.waitAfter elapsed = p.cut ∧ p.waitAfter elapsed ≤ hold := by
  obtain ⟨_,_,_,_,_,ready⟩ := valid
  have := ready elapsed inside
  unfold Plan.waitAfter
  omega

/-- A feasible plan remains feasible when its allowance equals the wait
after the shortest preparation. -/
theorem Buffered.tighten {hold : Nat} {p : Plan}
    (valid : request.Buffered cut duration cycles lo hi hold p) :
    request.Buffered cut duration cycles lo hi (p.waitAfter duration.first) p := by
  rw [buffered_iff] at valid ⊢
  obtain ⟨low,high,on,pass,ready,early,_⟩ := valid
  exact ⟨low,high,on,pass,ready,early,by unfold Plan.waitAfter; omega⟩

end

end VariablePreparation

end Gamelib.TransitionRule
