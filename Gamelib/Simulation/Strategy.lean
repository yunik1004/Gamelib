import Gamelib.Core.Probability.Expectation

namespace Gamelib

/-- A finite two-player game. The payoff components belong to row and column respectively. -/
structure Contest (A B : Type) where
  rows : List A
  columns : List B
  payoff : A → B → Rat × Rat

namespace Contest
variable {A B : Type} (g : Contest A B)

def expected (x : Distribution A) (y : Distribution B) :=
  (x.expectation fun a => y.expectation fun b => (g.payoff a b).1,
   y.expectation fun b => x.expectation fun a => (g.payoff a b).2)

def deviations (x : Distribution A) (y : Distribution B) :=
  let (u,v) := g.expected x y
  (g.rows.filter fun a => u < y.expectation fun b => (g.payoff a b).1,
   g.columns.filter fun b => v < x.expectation fun a => (g.payoff a b).2)

def supported {T : Type} [DecidableEq T] (xs : List T) (d : Distribution T) :=
  d.entries.all fun (a,w) => w == 0 || xs.contains a

variable [DecidableEq A] [DecidableEq B]

def nash (x : Distribution A) (y : Distribution B) :=
  supported g.rows x && supported g.columns y &&
    (g.deviations x y).1.isEmpty && (g.deviations x y).2.isEmpty

theorem nash_iff (x : Distribution A) (y : Distribution B) :
    g.nash x y ↔ supported g.rows x ∧ supported g.columns y ∧
      (∀ a ∈ g.rows, (y.expectation fun b => (g.payoff a b).1) ≤ (g.expected x y).1) ∧
      ∀ b ∈ g.columns, (x.expectation fun a => (g.payoff a b).2) ≤ (g.expected x y).2 := by
  simp [nash,deviations,List.filter_eq_nil_iff,and_assoc,Rat.not_lt]

def pureEquilibria :=
  g.rows.flatMap fun a => g.columns.filterMap fun b =>
    if g.nash (.certain a) (.certain b) then some (a,b) else none

/-- Compare expected payoffs in games whose two utilities share a scale. -/
def balanced (x : Distribution A) (y : Distribution B) (tolerance : Rat) :=
  let (u,v) := g.expected x y
  decide (max (u-v) (v-u) ≤ tolerance)

private def mix {T : Type} (a b : T) (p : Rat) : Option (Distribution T) := do
  guard (0 < p && p < 1)
  let n := p.num.toNat
  if h : 0 < n then
    return ⟨[(a,n),(b,p.den-n)],by simp; omega⟩
  else none

private def candidate : Option (Distribution A × Distribution B) := do
  let [a,c] := g.rows | none
  let [b,d] := g.columns | none
  let r := (g.payoff a b).1 - (g.payoff c b).1
  let s := (g.payoff a d).1 - (g.payoff c d).1
  let t := (g.payoff a b).2 - (g.payoff a d).2
  let u := (g.payoff c b).2 - (g.payoff c d).2
  guard (r != s && t != u)
  let x ← mix a c (u/(u-t))
  let y ← mix b d (s/(s-r))
  return (x,y)

/-- Solve both indifference equations for a unique interior 2 by 2 candidate. -/
def interior := g.candidate.filter fun (x,y) => g.nash x y

theorem interior_sound {x : Distribution A} {y : Distribution B}
    (h : g.interior = some (x,y)) : g.nash x y := by
  unfold interior at h
  cases e : g.candidate with
  | none => simp [e] at h
  | some pair =>
    simp [e,Option.filter] at h
    obtain ⟨ok,rfl⟩ := h
    exact ok

end Contest

/-- Observations restrict each player's choices under a common prior. -/
structure Bayesian (W X Y A B : Type) where
  prior : Distribution W
  rowView : W → X
  columnView : W → Y
  payoff : W → A → B → Rat × Rat

namespace Bayesian
variable {W X Y A B : Type} (g : Bayesian W X Y A B)

/-- Named plans make strategies comparable even when observation types are infinite. -/
def strategic {I J : Type} (rows : List I) (columns : List J)
    (row : I → X → A) (column : J → Y → B) : Contest I J :=
  ⟨rows,columns,fun i j =>
    let outcome := fun w => g.payoff w (row i (g.rowView w)) (column j (g.columnView w))
    (g.prior.expectation fun w => (outcome w).1,g.prior.expectation fun w => (outcome w).2)⟩

end Bayesian
end Gamelib
