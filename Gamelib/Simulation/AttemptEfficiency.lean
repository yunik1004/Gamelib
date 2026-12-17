import Gamelib.Simulation.AttemptMenu.Cache

namespace Gamelib.AttemptMenu
variable {S A : Type}

structure Efficiency where
  chance : Rat
  spend : Rat
deriving BEq, Repr

/-- Prefer higher success probability, then lower expected total spending. -/
def Efficiency.AtLeast (x y : Efficiency) : Prop :=
  y.chance ≤ x.chance ∧ (y.chance = x.chance → x.spend ≤ y.spend)

instance (x y : Efficiency) : Decidable (x.AtLeast y) := by
  unfold Efficiency.AtLeast
  infer_instance

private theorem Efficiency.refl (x : Efficiency) : x.AtLeast x :=
  ⟨Rat.le_refl,fun _ => Rat.le_refl⟩

private theorem Efficiency.AtLeast.trans {x y z : Efficiency}
    (h : x.AtLeast y) (k : y.AtLeast z) : x.AtLeast z := by
  refine ⟨Rat.le_trans k.1 h.1,fun eq => ?_⟩
  have e := Rat.le_antisymm h.1 (eq ▸ k.1 : x.chance ≤ y.chance)
  exact Rat.le_trans (h.2 e) (k.2 (eq.trans e.symm))

private theorem Efficiency.flip {x y : Efficiency} (h : ¬x.AtLeast y) : y.AtLeast x := by
  by_cases e : x.chance = y.chance
  · exact ⟨by rw [e]; exact Rat.le_refl,fun _ => Rat.not_lt.mp fun lt =>
      h ⟨by rw [e]; exact Rat.le_refl,fun _ => Rat.le_of_lt lt⟩⟩
  exact ⟨Rat.not_lt.mp fun lt => h ⟨Rat.le_of_lt lt,fun eq => False.elim (e eq.symm)⟩,
    fun eq => False.elim (e eq)⟩

structure Decision (A : Type) where
  choice : Option A
  score : Efficiency
deriving BEq, Repr

private def selectBest (initial : Decision A) (options : List (Decision A)) :=
  options.foldl (fun x y => if x.score.AtLeast y.score then x else y) initial

private theorem selectBest_spec (initial : Decision A) (options : List (Decision A)) :
    let w := selectBest initial options
    w ∈ initial :: options ∧ ∀ x ∈ initial :: options, w.score.AtLeast x.score := by
  induction options generalizing initial with
  | nil => simp [selectBest,Efficiency.refl]
  | cons a rest ih =>
    unfold selectBest
    rw [List.foldl_cons]
    split
    · rename_i h
      obtain ⟨mem,bound⟩ := ih initial
      refine ⟨?_,?_⟩
      · simp only [List.mem_cons] at mem ⊢
        exact mem.imp_right Or.inr
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact bound _ (by simp)
      rcases List.mem_cons.mp m with rfl|m
      · exact (bound initial (by simp)).trans h
      exact bound x (by simp [m])
    · rename_i h
      obtain ⟨mem,bound⟩ := ih a
      refine ⟨List.mem_cons_of_mem _ mem,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact (bound a (by simp)).trans (Efficiency.flip h)
      exact bound x m

variable (menu : AttemptMenu S A)

private def options (s : S) (b : Nat) (future : S → Nat → Efficiency) :=
  ((menu.actions s).filter fun a => (menu.draw s a).cost ≤ b).map fun a =>
    let step := menu.draw s a
    -- Share the recursive decision across both means and skip zero-weight successors.
    let results := step.table.map fun t => Thunk.mk fun _ => future t (b-step.cost)
    Decision.mk (some a) ⟨results.expectation (fun r => r.get.chance),
      step.cost + results.expectation (fun r => r.get.spend)⟩

/-- Break success ties by expected spending. Stop wins exact ties, followed by
actions in menu order. -/
def efficient (s : S) (b : Nat) : Nat → Decision A
  | 0 => ⟨none,if menu.goal s then ⟨1,0⟩ else ⟨0,0⟩⟩
  | n+1 =>
    if menu.goal s then ⟨none,⟨1,0⟩⟩
    else selectBest ⟨none,⟨0,0⟩⟩ (menu.options s b fun t k => (efficient t k n).score)

def efficientPolicy : AttemptPolicy S where
  goal := menu.goal
  choose s b n := (menu.efficient s b n).choice.map (menu.draw s)

private theorem candidates (s : S) (b n : Nat) (miss : ¬menu.goal s) :
    let w := menu.efficient s b (n+1)
    let ds := ⟨none,⟨0,0⟩⟩ :: menu.options s b (fun t k => (menu.efficient t k n).score)
    w ∈ ds ∧ ∀ d ∈ ds, w.score.AtLeast d.score := by
  rw [efficient,ite_eq_right miss]
  exact selectBest_spec _ _

theorem efficient_choice {s : S} {b n : Nat} {a : A}
    (hit : (menu.efficient s b n).choice = some a) :
    a ∈ menu.actions s ∧ (menu.draw s a).cost ≤ b := by
  cases n with
  | zero => simp [efficient] at hit
  | succ n =>
    by_cases goal : menu.goal s
    · simp [efficient,goal] at hit
    rcases List.mem_cons.mp (menu.candidates s b n goal).1 with stop|m
    · simp [stop] at hit
    obtain ⟨x,mem,eq⟩ := List.mem_map.mp m
    simp [← eq] at hit
    subst x
    simpa using mem

theorem allows_efficientPolicy : menu.Allows menu.efficientPolicy := by
  refine ⟨rfl,?_⟩
  intro s b n step hit
  obtain ⟨a,h,eq⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨a,(menu.efficient_choice h).1,eq⟩

variable [DecidableEq S]

theorem efficient_spec (s : S) (b n : Nat) :
    menu.efficientPolicy.successChance s b n = (menu.efficient s b n).score.chance ∧
    menu.efficientPolicy.expectedSpend s b n = (menu.efficient s b n).score.spend := by
  induction n generalizing s b with
  | zero =>
    rw [AttemptPolicy.successChance_zero,AttemptPolicy.expectedSpend_zero,efficient]
    simp only [efficientPolicy]
    split <;> simp_all
  | succ n ih =>
    rw [AttemptPolicy.successChance_step,AttemptPolicy.expectedSpend_step]
    simp only [fun t k => (ih t k).1,fun t k => (ih t k).2]
    simp only [efficientPolicy]
    by_cases goal : menu.goal s
    · simp [efficient,goal]
    rcases List.mem_cons.mp (menu.candidates s b n goal).1 with stop|m
    · simp [goal,stop]
    obtain ⟨a,mem,eq⟩ := List.mem_map.mp m
    have cost := of_decide_eq_true (List.mem_filter.mp mem).2
    simp [goal,← eq,cost,Distribution.expectation_map,Thunk.get]

/-- Maximize success among allowed policies. Minimize expected spending among
policies that achieve the same success probability. -/
theorem efficient_optimal {p : AttemptPolicy S} (legal : menu.Allows p) (s : S) (b n : Nat) :
    (menu.efficient s b n).score.AtLeast ⟨p.successChance s b n,p.expectedSpend s b n⟩ := by
  induction n generalizing s b with
  | zero =>
    rw [AttemptPolicy.successChance_zero,AttemptPolicy.expectedSpend_zero,legal.1,efficient]
    split <;> exact Efficiency.refl _
  | succ n ih =>
    rw [AttemptPolicy.successChance_step,AttemptPolicy.expectedSpend_step,legal.1]
    by_cases goal : menu.goal s
    · simp only [efficient,goal,↓reduceIte]
      exact Efficiency.refl _
    simp only [ite_eq_right goal]
    have bound := (menu.candidates s b n goal).2
    have stop := bound ⟨none,⟨0,0⟩⟩ (List.mem_cons_self ..)
    cases h : p.choose s b (n+1) with
    | none => exact stop
    | some step =>
      obtain ⟨a,m,rfl⟩ := legal.2 _ _ _ _ h
      by_cases ok : (menu.draw s a).cost ≤ b
      · have mem := (List.mem_filter (p := fun x => decide ((menu.draw s x).cost ≤ b))).mpr
          ⟨m,decide_eq_true ok⟩
        unfold options at bound
        have cmp := bound _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))
        apply cmp.trans
        simp only [ok,↓reduceIte,Distribution.expectation_map,Efficiency.AtLeast]
        exact ⟨Distribution.expectation_mono _ fun t _ => (ih t _).1,fun tie =>
          Rat.add_le_add_left.mpr (Distribution.expectation_mono_on_ties _
            (fun t => (ih t _).1) (fun t => (ih t _).2) tie)⟩
      · simpa only [ite_eq_right ok] using stop

theorem efficient_chance (s : S) (b n : Nat) :
    (menu.efficient s b n).score.chance = (menu.best s b n).value := by
  rw [← (menu.efficient_spec s b n).1]
  apply Rat.le_antisymm (menu.best_optimal menu.allows_efficientPolicy s b n)
  rw [← menu.policy_successChance,(menu.efficient_spec s b n).1]
  exact (menu.efficient_optimal menu.allows_policy s b n).1

/-- Recurrence for minimum mean spending among optimal choices. -/
def efficiencyRule : Recurrence menu (Decision A) where
  direct := menu.efficient
  step s b _ next :=
    selectBest ⟨none,⟨0,0⟩⟩ (menu.options s b fun t c => (next t c).score)
  step_eq s b n miss := by rw [efficient,ite_eq_right miss]

/-- The initial choice with both means, a policy for later draws and the number
of distinct decisions computed, including terminal states. -/
structure EfficientSolution (S A : Type) where
  first : Decision A
  policy : AttemptPolicy S
  count : Nat

variable [Hashable S]

/-- Cache the minimum-spending policy among those with maximal success.
Outside queries reuse prepared decisions across branches without changing the count. -/
def solveEfficient (s : S) (budget limit : Nat) : EfficientSolution S A :=
  let (decideAt,count) := menu.efficiencyRule.prepareOnDemand s budget limit
  ⟨decideAt s budget limit,
    ⟨menu.goal,fun t b n => (decideAt t b n).choice.map (menu.draw t)⟩,count⟩

theorem solveEfficient_spec (s : S) (budget limit : Nat) :
    (menu.solveEfficient s budget limit).first = menu.efficient s budget limit ∧
    (menu.solveEfficient s budget limit).policy = menu.efficientPolicy := by
  simp only [solveEfficient,Recurrence.prepareOnDemand_eq,Recurrence.prepare_eq]
  exact ⟨rfl,rfl⟩

/-- Compare success and mean spending for multiple starting conditions with one cache. -/
def solveEfficientMany (requests : List (S × Nat × Nat)) : List (Decision A) × Nat :=
  menu.efficiencyRule.evaluateMany requests

theorem solveEfficientMany_eq (requests : List (S × Nat × Nat)) :
    (menu.solveEfficientMany requests).1 = requests.map (fun (s,b,n) => menu.efficient s b n) :=
  menu.efficiencyRule.evaluateMany_eq requests

theorem solveEfficientMany_singleton (s : S) (b n : Nat) :
    menu.solveEfficientMany [(s,b,n)] =
      ([(menu.solveEfficient s b n).first],(menu.solveEfficient s b n).count) := rfl

end Gamelib.AttemptMenu
