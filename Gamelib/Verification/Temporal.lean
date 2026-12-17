import Gamelib.Core.Foundation.Types
import Gamelib.Time.Spacetime.Basic
import Gamelib.Verification.Progress

namespace Gamelib

/-- Each trigger needs a response in its own inclusive interval. -/
structure Response (E : Type) where
  trigger : E → Bool
  answers : E → E → Bool
  delay : Interval Nat

inductive Verdict where
  | met | pending | missed
  deriving DecidableEq, Repr

namespace Response
variable {E : Type} (r : Response E)

def answered (untilTick : Nat) (events : Timeline Nat E) (t : Timed Nat E) :=
  events.any fun u => r.answers t.event u.event && t.atTime ≤ u.atTime &&
    u.atTime ≤ untilTick && decide (r.delay.contains (u.atTime - t.atTime))

def status (untilTick : Nat) (events : Timeline Nat E) (t : Timed Nat E) : Verdict :=
  if r.answered untilTick events t then .met
  else if t.atTime + r.delay.last ≤ untilTick then .missed else .pending

def obligations (untilTick : Nat) (events : Timeline Nat E) :=
  (events.filter fun t => t.atTime ≤ untilTick && r.trigger t.event).map
    fun t => (t,r.status untilTick events t)

theorem missed_iff (now : Nat) (events : Timeline Nat E) (t : Timed Nat E) :
    r.status now events t = .missed ↔
    t.atTime + r.delay.last ≤ now ∧ r.answered now events t = false := by
  unfold status
  split <;> simp_all

end Response

namespace Progress
variable {S : Type} [DecidableEq S] (m : Progress S)

/-- Every path must reach a goal. Reject non-goal dead ends and nondecreasing edges. -/
def stalls := m.states.filter fun s =>
  !m.goal s && ((m.next s).isEmpty ||
    !(m.next s).all fun t => m.states.contains t && m.rank t < m.rank s)

def descending : Prop := ∀ s ∈ m.states, m.goal s = false →
    m.next s ≠ [] ∧ ∀ t ∈ m.next s, t ∈ m.states ∧ m.rank t < m.rank s

theorem stalls_iff : m.stalls = [] ↔ m.descending := by
  simp [stalls,descending,List.filter_eq_nil_iff]

/-- All maximal paths visit a goal. Branches stop at their first goal. -/
inductive Inevitable : S → Prop where
  | done (s : S) : m.goal s = true → Inevitable s
  | advance (s : S) : m.next s ≠ [] → (∀ t ∈ m.next s, Inevitable t) → Inevitable s

omit [DecidableEq S] in
theorem inevitable (ok : m.descending) (s : S) (hs : s ∈ m.states) : m.Inevitable s := by
  cases h : m.goal s with
  | true => exact .done s h
  | false =>
    obtain ⟨live,lower⟩ := ok s hs h
    refine .advance s live ?_
    intro t ht
    have lt := (lower t ht).2
    exact inevitable ok t (lower t ht).1
termination_by m.rank s

instance : Decidable m.descending :=
  decidable_of_iff (m.stalls = []) m.stalls_iff

instance : Decidable m.valid :=
  decidable_of_iff (m.faults = []) m.faults_iff

omit [DecidableEq S]
/-- For concrete models, discharge the finite certificate and start membership by reduction. -/
theorem mustFinish (start : S) (ok : m.descending := by decide)
    (inside : start ∈ m.states := by decide) : m.Inevitable start :=
  m.inevitable ok start inside

theorem canFinish (start : S) (ok : m.valid := by decide)
    (inside : start ∈ m.states := by decide) : m.SoftlockFree start :=
  m.safe ok inside
end Progress
end Gamelib
