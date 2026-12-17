import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Compact

/-! Track how a distribution of player strategies changes across rounds and balance patches. -/

namespace Gamelib

/-- For each current strategy, give the distribution of its player's next choice.
All players respond to the same population before any changes take effect. -/
structure MetaDynamics (A : Type) where
  response : Distribution A → A → Distribution A

namespace MetaDynamics

variable {A : Type}

/-- Expected payoff of one strategy against an independent draw from the population. -/
def score (payoff : A → A → Rat) (population : Distribution A) (strategy : A) : Rat :=
  population.expectation (payoff strategy)

-- Keep the first lookup separate from the call for each player.
@[noinline, nospecialize] private def staged {X Y Z : Type} (f : X → Y) (g : Y → Z) :
    X → Z := fun x => g (f x)

/-- Sample a peer from the current population. If its expected payoff is
strictly higher, copy its strategy when the independent adoption draw is true.
A tie keeps the original strategy. -/
def copyBetter (payoff : A → A → Rat) (adopt : Distribution Bool) : MetaDynamics A where
  response := staged
    (fun population => (population, population.map (fun peer => (peer,score payoff population peer))))
    (fun data current =>
      let baseline := score payoff data.1 current
      data.2.bind fun peer =>
        if baseline < peer.2 then adopt.map (fun yes => if yes then peer.1 else current)
        else .certain current)

variable [DecidableEq A] (m : MetaDynamics A) (population : Distribution A)

/-- Apply one simultaneous update and combine equal strategies with exact weights. -/
def step : Distribution A :=
  (population.bind (m.response population)).compact

theorem step_probability (event : A → Bool) :
    (m.step population).probability event =
      population.expectation fun a => (m.response population a).probability event := by
  rw [step, Distribution.probability_compact, Distribution.probability_bind]

/-- Recompute the response to the population each round. Zero rounds preserve
the original rows. Exact denominators can grow rapidly for mixed adoption. -/
def advance (rounds : Nat) := Nat.repeat m.step rounds population

theorem advance_add (rounds extra : Nat) :
    m.advance population (rounds + extra) = m.advance (m.advance population rounds) extra := by
  induction extra with
  | zero => rfl
  | succ n ih =>
    unfold advance at *
    rw [Nat.add_succ,Nat.repeat.eq_2,ih,Nat.repeat.eq_2]

/-- A fixed distribution remains unchanged for every subsequent round of this policy. -/
theorem advance_stable (fixed : m.step population = population) (rounds : Nat) :
    m.advance population rounds = population := by
  induction rounds with
  | zero => rfl
  | succ n ih =>
    change m.step (m.advance population n) = _
    rw [ih,fixed]

/-- Each patch specifies a response policy and how many rounds it stays in effect. -/
def schedule (patches : List (MetaDynamics A × Nat)) : Distribution A :=
  patches.foldl (fun d patch => patch.1.advance d patch.2) population

theorem schedule_append (early late : List (MetaDynamics A × Nat)) :
    schedule population (early ++ late) = schedule (schedule population early) late :=
  List.foldl_append

/-- Copying improves or preserves average payoff against the previous opponents.
The opponents in the next round can change too. -/
theorem copyBetter_improves (payoff : A → A → Rat) (adopt : Distribution Bool) :
    population.expectation (score payoff population) ≤
      ((copyBetter payoff adopt).step population).expectation (score payoff population) := by
  rw [step,Distribution.expectation_compact,Distribution.expectation_bind]
  apply Distribution.expectation_mono
  intro current _
  simp only [copyBetter,staged,Distribution.expectation_bind,Distribution.expectation_map]
  conv => lhs; rw [← population.expectation_const (score payoff population current)]
  apply Distribution.expectation_mono
  intro peer _
  split
  · rename_i better
    rw [Distribution.expectation_map,← adopt.expectation_const (score payoff population current)]
    apply Distribution.expectation_mono
    intro yes _
    cases yes
    · exact Rat.le_refl
    · exact Rat.le_of_lt better
  · rw [Distribution.expectation_certain]
    exact Rat.le_refl

end MetaDynamics
end Gamelib
