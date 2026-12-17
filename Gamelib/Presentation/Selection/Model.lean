import Gamelib.Presentation.Representation.Basic

/-! Describe catalog choices and directed slot rules independently of assignment search. -/

namespace Gamelib

/-- Slot requirements and directed relations over a finite asset catalog. -/
structure AssetPlan (I S D : Type) where
  catalog : List (Asset I D)
  eligible : S → Asset I D → Bool
  relates : S → S → Asset I D → Asset I D → Bool := fun _ _ _ _ => true

namespace AssetPlan
variable {I S D R P : Type}

/-- Use the same rule predicates for candidate selection and mounted asset checks. -/
def ofRules (catalog : List (Asset I D)) (test : R → Asset I D → Bool)
    (compareAssets : P → Asset I D → Asset I D → Bool)
    (rules : S → List R) (relations : S → S → List P) : AssetPlan I S D where
  catalog := catalog
  eligible s a := (rules s).all fun r => test r a
  relates s t a b := (relations s t).all fun r => compareAssets r a b

variable (plan : AssetPlan I S D)

def candidates (slot : S) : List (Asset I D) :=
  plan.catalog.filter (plan.eligible slot)

/-- Candidate bindings for one row of the assignment problem. -/
def choices (slot : S) := (plan.candidates slot).map (slot,·)

/-- Check both directed relations for a pair of bindings. -/
def compatible (a b : S × Asset I D) : Bool :=
  plan.relates a.1 b.1 a.2 b.2 && plan.relates b.1 a.1 b.2 a.2

/-- The slot names of unmet preferences, in selection order. -/
def missed (keep : S → Asset I D → Bool) (bs : List (S × Asset I D)) :=
  (bs.filter fun b => !keep b.1 b.2).map Prod.fst

def Fits (slots : List S) (bindings : List (S × Asset I D)) : Prop :=
  bindings.map Prod.fst = slots ∧
  (∀ b ∈ bindings, b.2 ∈ plan.catalog ∧ plan.eligible b.1 b.2) ∧
  bindings.Pairwise (fun a b =>
    plan.relates a.1 b.1 a.2 b.2 ∧ plan.relates b.1 a.1 b.2 a.2)

def Feasible (slots : List S) := ∃ bindings, plan.Fits slots bindings

theorem find_unique {A K : Type} [DecidableEq K] (key : A → K)
    {xs : List A} (unique : (xs.map key).Nodup) {x : A} (mem : x ∈ xs) :
    xs.find? (fun y => key y == key x) = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | m
    · simp
    · have ne : key y ≠ key x := fun eq =>
        unique.1 (eq ▸ List.mem_map_of_mem (f := key) m)
      simp [ne,ih unique.2 m]

end AssetPlan
end Gamelib
