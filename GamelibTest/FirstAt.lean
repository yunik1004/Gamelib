import Gamelib.Time.FirstAt

open Gamelib.Capacity

private theorem atTick (n : Nat) : FirstAt (· = n) (some n) :=
  ⟨rfl,fun _ lt => Nat.ne_of_lt lt⟩

private theorem absent : FirstAt (fun _ => False) none := fun _ => id

example : FirstAt (fun t => t = 5 ∨ t = 2) (some 2) := (atTick 5).merge (atTick 2)
example : FirstAt (fun t => t = 2 ∨ t = 5) (some 2) := (atTick 2).merge (atTick 5)
example : FirstAt (fun t => t = 0 ∨ t = 0) (some 0) := (atTick 0).merge (atTick 0)
example : FirstAt (fun t => False ∨ t = 1) (some 1) := absent.merge (atTick 1)
example : FirstAt (fun t => t = 1 ∨ False) (some 1) := (atTick 1).merge absent
example : FirstAt (fun _ => False ∨ False) none := absent.merge absent

example (n : Nat) : ¬∃ t < n, t = n := by
  rw [← (atTick n).before n]
  simp

example (n : Nat) : ∃ t ≤ n, t = n := by
  rw [← (atTick n).by_deadline n]
  simp
