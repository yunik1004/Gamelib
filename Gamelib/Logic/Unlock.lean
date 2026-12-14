namespace Gamelib

/-- A permanent fact becomes available once all prerequisites of any one producer hold. -/
structure Unlock (F : Type) where
  requires : List F
  grants : F
  deriving Repr

namespace Unlock
variable {F : Type} [DecidableEq F] (rules : List (Unlock F))

def expand (known : List F) :=
  (known ++ rules.filterMap fun r =>
    if r.requires.all known.contains then some r.grants else none).eraseDups

def closure (seed : List F) : List F :=
  let rec grow (known : List F) : Nat → List F
    | 0 => known
    | n+1 =>
      let more := expand rules known
      if more.length == known.length then known else grow more n
  grow seed.eraseDups rules.length

/-- Keep one entry per blocked producer, including the exact prerequisites still absent. -/
def blocked (seed : List F) : List (F × List F) :=
  let known := closure rules seed
  rules.filterMap fun r =>
    if known.contains r.grants then none else
      some (r.grants,r.requires.filter (!known.contains ·))

inductive Obtainable (seed : List F) : F → Prop where
  | given {x : F} : x ∈ seed → Obtainable seed x
  | apply {r : Unlock F} : r ∈ rules →
      (∀ x ∈ r.requires, Obtainable seed x) → Obtainable seed r.grants

/-- A closed superset of the starting facts certifies that facts outside it cannot unlock. -/
theorem unreachable (seed known : List F) (base : ∀ f ∈ seed, f ∈ known)
    (closed : ∀ f ∈ expand rules known, f ∈ known)
    {goal : F} (missing : goal ∉ known) : ¬Obtainable rules seed goal := by
  intro h
  apply missing
  clear missing
  induction h with
  | given h => exact base _ h
  | apply hr _ ih =>
    apply closed
    simp only [expand,List.mem_eraseDups,List.mem_append,List.mem_filterMap]
    exact .inr ⟨_,hr,by simpa [List.all_eq_true] using ih⟩

end Unlock
end Gamelib
