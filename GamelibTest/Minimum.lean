import Gamelib.Core.Minimum

namespace GamelibTest.Minimum
open Gamelib

-- Candidates need no equality instance, even when two scores tie.
example {I : Type} (cost : I → Nat) (high a b : I)
    (lower : cost a < cost high) (tie : cost b = cost a) :
    [high,a,b].minOn? cost = some a := by
  apply (minOn?_eq_some_iff cost _ _).mpr
  constructor
  · simp [tie, Nat.le_of_lt lower]
  · have ne : (cost high == cost a) = false := by simpa using Nat.ne_of_gt lower
    simp [List.find?, ne]

example {I : Type} (cost : I → Nat) : ([] : List I).minOn? cost = none := by
  have spec := minOn?_spec cost []
  cases h : ([] : List I).minOn? cost with
  | none => rfl
  | some x => rw [h] at spec; cases spec.1

-- The tag distinguishes scores, but only the priority affects their order.
private structure Score where
  priority : Nat
  tag : Bool
  deriving DecidableEq

private instance : LE Score := ⟨fun a b => a.priority ≤ b.priority⟩
private instance : DecidableLE Score := fun a b =>
  inferInstanceAs (Decidable (a.priority ≤ b.priority))
private instance : Std.IsLinearPreorder Score where
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_total _ _ := Nat.le_total _ _

example {I : Type} (score : I → Score) (xs : List I) (x : I)
    (hit : xs.minOn? score = some x) :
    x ∈ xs ∧ xs.find? (fun y => score y == score x) = some x := by
  have spec := minOn?_spec score xs
  rw [hit] at spec
  exact ⟨spec.1, minOn?_first hit⟩

-- The second score is minimal and appears first with its exact tag.
-- This does not characterize the winner without antisymmetry.
private def rank (b : Bool) : Score := ⟨0,b⟩
#guard [false,true].all (fun b => decide (rank true ≤ rank b))
#guard [false,true].find? (fun b => rank b == rank true) == some true
#guard [false,true].minOn? rank == some false
#guard [true,false].minOn? rank == some true

end GamelibTest.Minimum
