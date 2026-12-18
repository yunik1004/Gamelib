import Gamelib.Simulation.MarketDynamics

namespace GamelibTest.MarketDynamics
open Gamelib.MarketDynamics

#guard damp (-3) == 0
#guard damp 0 == 0
#guard damp (1/10) > (9/10)*(1/10)
#guard cross (1,2) == (2/3,1/2)
#guard excess (-3,2) == 3
#guard horizon (1 - 1/2) (1/2 * damp (1/2)) == 3
#guard after cross (1,0) 1000 == (1/1001,0)

example (n : Nat) (h : 3 ≤ n) : excess (after cross (1,0) n) ≤ 1/2 :=
  converge cross (1,0) cross_progress (by decide +kernel)
    (Nat.le_trans (by decide +kernel) h)

private def rise (s : Rat × Rat) := (s.1 + 1 + s.2*s.2, s.2+1)

example (start : Rat × Rat) (cap : Rat) (n : Nat)
    (h : horizon (cap - start.1) 1 ≤ n) : cap ≤ (after rise start n).1 :=
  diverge rise start Prod.fst (drift := 1) (by decide +kernel)
    (by
      intro s
      simp only [rise]
      by_cases h : 0 ≤ s.2
      · have := Rat.mul_nonneg h h
        grind
      · have pos : 0 ≤ -s.2 := by grind
        have := Rat.mul_nonneg pos pos
        grind) cap h

#guard (after rise (0,0) 3).1 == 8
#guard classify Bool.not true 1 matches .cutoff false
#guard classify Bool.not true 2 matches .cycle 0 2 true
#guard classify (fun _ => true) false 2 matches .cycle 1 2 true

example (k : Nat) (hit : classify Bool.not true 2 = .cycle 0 2 true) :
    ∃ n, k ≤ n ∧ after Bool.not true n ≠ after Bool.not true (n+1) :=
  oscillates Bool.not true (i := 0) (j := 2) (budget := 2) (s := true)
    hit (by decide) k

example (n : Nat) (hit : classify (fun _ => true) false 2 = .cycle 1 2 true) :
    after (fun _ => true) false (1+n) = true :=
  stationary _ _ (budget := 2) hit n

end GamelibTest.MarketDynamics
