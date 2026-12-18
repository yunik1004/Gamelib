import Gamelib.Core.Minimum
import Gamelib.Core.Probability.Conditional
import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Indexed

/-! Update a shared belief from noisy observations and learn joint actions from team rewards. -/

namespace Gamelib.TeamLearning

variable {S O A : Type} (prior : Distribution S) (sensor : S → Distribution O)

/-- Pair each world with a sensor reading sampled in that world. -/
def joint : Distribution (S × O) :=
  prior.bind fun s => (sensor s).map (s, ·)

section
variable [DecidableEq S] [Hashable S] [DecidableEq O] (reading : O)

/-- Condition on the observed reading. An impossible observation returns none.
Repeated calls assume independent sensor noise conditional on the hidden state. -/
def posterior : Option (Distribution S) :=
  ((joint prior sensor).given (fun row => row.2 == reading)).map
    fun selected => (selected.map Prod.fst).compactIndexed

theorem posterior_isSome :
    (posterior prior sensor reading).isSome ↔
      0 < (joint prior sensor).probability (fun row => row.2 == reading) := by
  rw [posterior,Option.isSome_map,Distribution.given_isSome]

/-- The updated probability of a state predicate equals its joint mass
with the observation divided by the observation's mass. -/
theorem posterior_probability {updated : Distribution S}
    (ok : posterior prior sensor reading = some updated) (event : S → Bool) :
    updated.probability event =
      (joint prior sensor).probability (fun row => row.2 == reading && event row.1) /
      (joint prior sensor).probability (fun row => row.2 == reading) := by
  obtain ⟨selected,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [Distribution.compactIndexed_eq,Distribution.probability_compact,
    ← Distribution.probability_given h (fun row => event row.1)]
  unfold Distribution.probability
  rw [Distribution.expectation_map]
end

variable (plans : List A) (legal : S → A → Bool) (reward : S → A → Rat)

/-- A joint action must be legal in every world of positive weight. -/
def safe (plan : A) : Bool :=
  prior.entries.all fun row => row.2 == 0 || legal row.1 plan

/-- Choose a joint action maximizing expected team reward. Ties retain
the first legal plan in the supplied list. -/
def bestPlan? : Option A :=
  (plans.filter (safe prior legal)).minOn? fun a => -(prior.expectation fun s => reward s a)

theorem bestPlan?_spec :
    match bestPlan? prior plans legal reward with
    | none => ∀ a ∈ plans, safe prior legal a = false
    | some a => a ∈ plans ∧ safe prior legal a ∧ ∀ b ∈ plans, safe prior legal b →
        prior.expectation (fun s => reward s b) ≤ prior.expectation (fun s => reward s a) := by
  have spec := minOn?_filter_spec (fun a => -(prior.expectation fun s => reward s a))
    (safe prior legal) plans
  unfold bestPlan?

  cases h : (plans.filter (safe prior legal)).minOn? (fun a => -(prior.expectation fun s => reward s a)) <;> rw [h] at spec
  · exact spec
  · exact ⟨spec.1,spec.2.1,fun b m l => by have := spec.2.2 b m l; grind⟩

/-- Reward observations for joint actions. Start with `{}` and record one
shared payoff per trial. Keys can include context such as the opponent type. -/
structure Bandit (A : Type) [DecidableEq A] [Hashable A] where
  private outcomes : Std.HashMap A (Nat × Rat) := ∅

namespace Bandit

variable [DecidableEq A] [Hashable A] (b : Bandit A)

/-- Trial count and accumulated reward, both zero for a new action. -/
def stats (a : A) : Nat × Rat := b.outcomes.getD a (0,0)

/-- Credit one completed trial. Repeated observations count separately. -/
def record (a : A) (payoff : Rat) : Bandit A :=
  let (n,total) := b.stats a
  ⟨b.outcomes.insert a (n+1,total+payoff)⟩

/-- Process observations from left to right, retaining previous trials. -/
def train (observations : List (A × Rat)) : Bandit A :=
  observations.foldl (fun state row => state.record row.1 row.2) b

theorem stats_train (observations : List (A × Rat)) (a : A) :
    let samples := observations.filter fun row => row.1 == a
    (b.train observations).stats a =
      ((b.stats a).1 + samples.length,(b.stats a).2 + (samples.map Prod.snd).sum) := by
  induction observations generalizing b with
  | nil => simp [train,Rat.add_zero]
  | cons row rows ih =>
    obtain ⟨x,r⟩ := row
    change ((b.record x r).train rows).stats a = _
    rw [ih]
    by_cases eq : x = a
    · subst x
      simp [record,stats,Std.HashMap.getD_insert_self,Rat.add_assoc]
      omega
    · simp [record,stats,Std.HashMap.getD_insert,eq]

/-- Exact empirical mean, absent before the first observation. -/
def mean? (a : A) : Option Rat :=
  let (n,total) := b.stats a
  if n == 0 then none else some (total / n)

/-- Try each available joint action once in list order. After exploration
choose the first highest empirical mean. The caller supplies legal actions. -/
def choose? (available : List A) : Option A :=
  match available.find? (fun a => (b.mean? a).isNone) with
  | some a => some a
  | none => available.minOn? fun a => -(b.mean? a).getD 0

theorem choose?_optimal {available : List A} {a : A} {score : Rat}
    (chosen : b.choose? available = some a) (observed : b.mean? a = some score) :
    a ∈ available ∧ ∀ x ∈ available, ∃ r, b.mean? x = some r ∧ r ≤ score := by
  unfold choose? at chosen
  split at chosen
  · rename_i found
    cases chosen
    have unseen := List.find?_some found
    simp [observed] at unseen
  · rename_i seen
    have best := minOn?_spec (fun x => -(b.mean? x).getD 0) available
    rw [chosen] at best
    refine ⟨best.1,fun x hx => ?_⟩
    have tried := List.find?_eq_none.mp seen x hx
    cases result : b.mean? x with
    | none => simp [result] at tried
    | some r => exact ⟨r,rfl,by simpa [result,observed,Rat.neg_le_neg_iff] using best.2 x hx⟩

end Bandit
end Gamelib.TeamLearning
