import Gamelib.Core.Modifier
import Gamelib.Core.ModifierFrontier

namespace Gamelib.Modifier

/-- A rule may inspect the stat before and after each choice, update the state
or reject the path. Final acceptance can depend on the state and the final stat. -/
structure Conditional (S Id : Type) where
  initial : S
  next : S → Rat → Choice Id → Rat → Option S
  accept : S → Rat → Bool := fun _ _ => true

variable {S Id : Type}

/-- Add a stat test to a policy while retaining its transitions and final requirement. -/
def Policy.condition (p : Policy S Id) (test : Rat → Choice Id → Rat → Bool) :
    Conditional S Id where
  initial := p.initial
  next state before c after := if test before c after then p.next state c else none
  accept state _ := p.accept state

namespace Conditional

/-- Test each choice without keeping any additional state. -/
def onValue (test : Rat → Choice Id → Rat → Bool) : Conditional Unit Id where
  initial := ()
  next _ before c after := if test before c after then some () else none

variable (p : Conditional S Id)

private def replay (next : S → Rat → Choice Id → Rat → Option S) (s : S) (x : Rat) : List (Choice Id × Rat) → Option S
  | [] => some s
  | (c,y) :: rest => (next s x c y).bind fun t => replay next t y rest

/-- Read the stored intermediate values of a result, starting at the supplied base. -/
def finish? (base : Rat) (r : Result Id) := replay p.next p.initial base r.trace

def permits (base : Rat) (r : Result Id) :=
  (p.finish? base r).any fun s => p.accept s r.value

/-- Exhaustive reference for small tables. -/
def outcomes (base : Rat) (stages : List (Stage Id)) :=
  (Modifier.outcomes base stages).filter (p.permits base)

-- Distinct stat values can unlock different future choices even at the same state.
private def tracked (base : Rat) : Policy (S × Rat) Id where
  initial := (p.initial,base)
  next current c :=
    let y := run current.2 c.changes
    (p.next current.1 current.2 c y).map fun t => (t,y)
  accept current := p.accept current.1 current.2

private theorem replay_eq (base x final : Rat) (s : S) (stages : List (Stage Id))
    (trace : List (Choice Id × Rat)) (ok : ValidTrace x stages trace final) :
    (trace.map Prod.fst).foldlM (p.tracked base).next (s,x) =
      (replay p.next s x trace).map fun t => (t,final) := by
  induction stages generalizing x s trace with
  | nil =>
    cases trace with
    | nil => rw [ValidTrace] at ok; subst final; rfl
    | cons => contradiction
  | cons stage stages ih =>
    cases trace with
    | nil => contradiction
    | cons z trace =>
      obtain ⟨c,y⟩ := z
      obtain ⟨_,rfl,tail⟩ := ok
      cases h : p.next s x c (run x c.changes) with
      | none => simp [tracked,replay,h]
      | some t => simpa [tracked,replay,h] using ih _ t _ tail

private theorem outcomes_eq (base : Rat) (stages : List (Stage Id)) :
    (p.tracked base).outcomes base stages = p.outcomes base stages := by
  unfold Policy.outcomes outcomes
  apply List.filter_congr
  intro r m
  have eq : (p.tracked base).finish? r =
      (p.finish? base r).map (fun t => (t,r.value)) :=
    p.replay_eq base base r.value p.initial stages r.trace (outcomes_trace m)
  unfold Policy.permits permits
  rw [eq]
  cases p.finish? base r <;> rfl

variable [DecidableEq S] [Hashable S]

/-- Compute attainable extremes, grouping paths by both state and exact stat value. -/
def bounds (base : Rat) (stages : List (Stage Id)) :=
  (p.tracked base).bounds base stages

theorem bounds_spec (base : Rat) (stages : List (Stage Id)) :
    match p.bounds base stages with
    | none => p.outcomes base stages = []
    | some b => b.Exact (p.outcomes base stages) := by
  rw [← p.outcomes_eq base stages]
  exact (p.tracked base).bounds_spec base stages

theorem bounds_none_iff (base : Rat) (stages : List (Stage Id)) :
    p.bounds base stages = none ↔ p.outcomes base stages = [] := by
  rw [← p.outcomes_eq base stages]
  exact (p.tracked base).bounds_none_iff base stages

private def restrict (test : Rat → Bool) : Conditional S Id :=
  { p with accept := fun s v => p.accept s v && test v }

omit [DecidableEq S] [Hashable S] in
private theorem restricted (test : Rat → Bool) (base : Rat) (stages : List (Stage Id)) :
    (p.restrict test).outcomes base stages =
      (p.outcomes base stages).filter (fun r => test r.value) := by
  unfold outcomes
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  have same : (p.restrict test).finish? base r = p.finish? base r := rfl
  unfold permits
  rw [same]
  cases p.finish? base r <;> simp [restrict,Bool.and_comm]

/-- Find the smallest permitted final value satisfying a test, with its choice trace. -/
def least? (base : Rat) (stages : List (Stage Id)) (test : Rat → Bool) :=
  ((p.restrict test).bounds base stages).map Bounds.low

theorem least_spec (base : Rat) (stages : List (Stage Id)) (test : Rat → Bool) :
    match p.least? base stages test with
    | none => ∀ r ∈ p.outcomes base stages, ¬test r.value
    | some r => r ∈ p.outcomes base stages ∧ test r.value ∧
        ∀ y ∈ p.outcomes base stages, test y.value → r.value ≤ y.value := by
  have spec := (p.restrict test).bounds_spec base stages
  rw [restricted] at spec
  unfold least?
  cases h : (p.restrict test).bounds base stages with
  | none =>
    rw [h] at spec
    exact List.filter_eq_nil_iff.mp spec
  | some b =>
    rw [h] at spec
    obtain ⟨m,yes⟩ := List.mem_filter.mp spec.1
    exact ⟨m,yes,fun y mem ok => (spec.2.2 y (List.mem_filter.mpr ⟨mem,ok⟩)).1⟩

/-- Check the base and final values, requiring at least one permitted trace. -/
def validFor (t : Tuning) (stages : List (Stage Id)) :=
  t.validUnder (p.tracked t.initial) stages

theorem validFor_iff (t : Tuning) (stages : List (Stage Id)) :
    p.validFor t stages ↔ t.valid ∧ p.outcomes t.initial stages ≠ [] ∧
      ∀ r ∈ p.outcomes t.initial stages, t.minimum ≤ r.value ∧ r.value ≤ t.maximum := by
  rw [validFor,Tuning.validUnder_iff,outcomes_eq]

variable (goal other : Objective) (base initial : Rat) (changes : Choice Id → List Modifier)
  (stages : List (Stage Id))

/-- Compute two-stat tradeoffs after applying the running-stat conditions. -/
def tradeoffs :=
  (p.tracked base).tradeoffs goal other base initial changes stages

theorem tradeoffs_sound {y : Rat} {r : Result Id}
    (m : (y,r) ∈ p.tradeoffs goal other base initial changes stages) :
    r ∈ p.outcomes base stages ∧ y = r.stat initial changes := by
  rw [← p.outcomes_eq base stages]
  exact (p.tracked base).tradeoffs_sound goal other base initial changes stages m

theorem tradeoffs_pairwise :
    (p.tradeoffs goal other base initial changes stages).Pairwise fun a b =>
      ¬(goal.prefers a.2.value b.2.value ∧ other.prefers a.1 b.1) ∧
      ¬(goal.prefers b.2.value a.2.value ∧ other.prefers b.1 a.1) :=
  (p.tracked base).tradeoffs_pairwise goal other base initial changes stages

theorem tradeoffs_cover {r : Result Id} (m : r ∈ p.outcomes base stages) :
    ∃ y ∈ p.tradeoffs goal other base initial changes stages,
      goal.prefers y.2.value r.value ∧ other.prefers y.1 (r.stat initial changes) := by
  rw [← p.outcomes_eq base stages] at m
  exact (p.tracked base).tradeoffs_cover goal other base initial changes stages m

end Conditional

namespace Policy

/-- Check the transition into each recorded value, including the first step from the base. -/
def checks (test : Rat → Choice Id → Rat → Bool) (base : Rat) :
    List (Choice Id × Rat) → Prop
  | [] => True
  | (c,x) :: rest => test base c x ∧ checks test x rest

theorem condition_permits (p : Policy S Id) (test : Rat → Choice Id → Rat → Bool)
    (base : Rat) (r : Result Id) :
    (p.condition test).permits base r ↔ p.permits r ∧ checks test base r.trace := by
  suffices ∀ (s : S) (x : Rat) (tr : List (Choice Id × Rat)),
      (Conditional.replay (p.condition test).next s x tr).any p.accept ↔
      ((tr.map Prod.fst).foldlM p.next s).any p.accept ∧ checks test x tr from
    this p.initial base r.trace
  intro s x tr
  induction tr generalizing s x with
  | nil => simp [Conditional.replay,checks]
  | cons z tr ih =>
    obtain ⟨c,y⟩ := z
    by_cases h : test x c y
    · cases eq : p.next s c with
      | none => simp [condition,Conditional.replay,h,eq]
      | some t => simpa [condition,Conditional.replay,checks,h,eq] using ih t y
    simp [condition,Conditional.replay,checks,h]

end Policy
end Gamelib.Modifier
