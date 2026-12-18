/-! Retain possible worlds across observations and check joint plans against rival actions. -/

namespace Gamelib

/-- A finite list of possible worlds. The empty list signals inconsistent evidence. -/
structure Belief (S : Type) where
  worlds : List S
  deriving Repr, DecidableEq

namespace Belief
variable {S O A B : Type} (b : Belief S)

/-- Keep the worlds consistent with a sensor reading, in their original order. -/
def observe [DecidableEq O] (sensor : S → O) (reading : O) : Belief S :=
  ⟨b.worlds.filter fun s => sensor s == reading⟩

/-- Intersect two teammates' evidence about the same instant. -/
def share [DecidableEq S] (ally : Belief S) : Belief S :=
  ⟨b.worlds.filter (ally.worlds.contains ·)⟩

/-- Propagate uncertainty through one hidden turn. Combine repeated outcomes. -/
def predict [DecidableEq S] (next : S → List S) : Belief S :=
  ⟨(b.worlds.flatMap next).eraseDups⟩

theorem mem_observe [DecidableEq O] (sensor : S → O) (reading : O) (s : S) :
    s ∈ (b.observe sensor reading).worlds ↔ s ∈ b.worlds ∧ sensor s = reading := by
  simp [observe]

theorem mem_share [DecidableEq S] (ally : Belief S) (s : S) :
    s ∈ (b.share ally).worlds ↔ s ∈ b.worlds ∧ s ∈ ally.worlds := by
  simp [share]

theorem mem_predict [DecidableEq S] (next : S → List S) (s : S) :
    s ∈ (b.predict next).worlds ↔ ∃ x ∈ b.worlds, s ∈ next x := by
  simp [predict]

variable (replies : S → A → List B) (safe : S → A → B → Bool)

/-- A team commits to a single plan before observing the true world.
An empty reply list means the plan is illegal in that world. Model a pass
with an explicit reply if a rival can choose to do nothing. -/
def secure (plan : A) : Bool :=
  !b.worlds.isEmpty && b.worlds.all fun s =>
    let choices := replies s plan
    !choices.isEmpty && choices.all (safe s plan)

/-- Try joint plans in preference order. Reject inconsistent evidence. -/
def secure? (plans : List A) : Option A := plans.find? (b.secure replies safe)

theorem secure_iff (plan : A) :
    b.secure replies safe plan ↔ b.worlds ≠ [] ∧
      ∀ s ∈ b.worlds, replies s plan ≠ [] ∧ ∀ r ∈ replies s plan, safe s plan r := by
  simp [secure]

theorem secure?_isSome (plans : List A) :
    (b.secure? replies safe plans).isSome ↔ ∃ plan ∈ plans, b.secure replies safe plan := by
  simp [secure?]

theorem secure?_sound {plans : List A} {plan : A}
    (hit : b.secure? replies safe plans = some plan) :
    plan ∈ plans ∧ b.worlds ≠ [] ∧
      ∀ s ∈ b.worlds, replies s plan ≠ [] ∧ ∀ r ∈ replies s plan, safe s plan r :=
  ⟨List.mem_of_find?_eq_some hit,(b.secure_iff replies safe plan).mp (List.find?_some hit)⟩

end Belief
end Gamelib
