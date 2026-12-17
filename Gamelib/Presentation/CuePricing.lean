import Gamelib.Core.Threshold.Basic
import Gamelib.Logic.Bands.Thresholds
import Gamelib.Core.BudgetIndex
import Gamelib.Core.Charge
import Gamelib.Presentation.CuePool.Choice

namespace Gamelib

variable {E C I : Type} (rates : List (CuePool E C I × Charge))

/-- Each row charges for the increase above its pool's configured limit.
Repeated rows contribute separately. -/
def CuePool.upgradeCost (trace : Timeline Nat (Cue E C I)) :=
  (rates.map fun row => row.2.cost (row.1.increase trace)).sum

theorem CuePool.upgradeCost_sublist {xs ys : Timeline Nat (Cue E C I)} (sub : xs.Sublist ys) :
    upgradeCost rates xs ≤ upgradeCost rates ys := by
  induction rates with
  | nil => exact Nat.le_refl _
  | cons row rest ih =>
    simp only [upgradeCost,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (row.2.mono (row.1.increase_sublist sub)) ih

variable (hard : List (CuePool E C I))

/-- Enforce hard limits and a shared budget for all priced pool increases. -/
def CueConstraint.priced (budget : Nat) : CueConstraint E C I where
  test trace := (pools hard).test trace && CuePool.upgradeCost rates trace ≤ budget
  down sub ok := by
    obtain ⟨limits,price⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨(pools hard).down sub limits,
      decide_eq_true (Nat.le_trans (CuePool.upgradeCost_sublist rates sub) (of_decide_eq_true price))⟩

namespace CuePlan

variable [DecidableEq E] [DecidableEq C] [DecidableEq I]

/-- Minimize upgrade cost subject to a cap on new cues, then minimize their count. Fixed occurrences
contribute to demand, including any overloads they cause on their own. -/
def cheapestUpgradesWithin? (plan : CuePlan E C I) (through : Nat)
    (prices : List (CuePool E C I × Charge)) (limits : List (CuePool E C I))
    (cap : Nat) (fixed offers : Timeline Nat (Cue E C I)) : Option (Nat × Timeline Nat (Cue E C I)) := do
  let low := CuePool.upgradeCost prices fixed
  let high := CuePool.upgradeCost prices (fixed ++ offers)
  let extra ← Threshold.find? (fun k =>
    plan.canChooseCuesWithin through (.priced prices limits (low+k)) cap fixed offers) (high-low)
  let xs ← plan.chooseCuesWhere? through (.priced prices limits (low+extra)) fixed offers
  return (low+extra,xs)

theorem cheapestUpgradesWithin_spec (plan : CuePlan E C I) (through : Nat)
    (prices : List (CuePool E C I × Charge)) (limits : List (CuePool E C I))
    (cap : Nat) (fixed offers : Timeline Nat (Cue E C I)) :
    let valid := fun xs => plan.FitsPools through id limits fixed offers xs ∧ xs.length ≤ cap
    let cost := fun xs => CuePool.upgradeCost prices (fixed ++ xs)
    match plan.cheapestUpgradesWithin? through prices limits cap fixed offers with
    | none => ¬ ∃ xs, valid xs
    | some (n,xs) => valid xs ∧ cost xs = n ∧
        (∀ ys, valid ys → n ≤ cost ys) ∧
        (∀ ys, valid ys → cost ys ≤ n → xs.length ≤ ys.length) := by
  let valid := fun xs => plan.FitsPools through id limits fixed offers xs ∧ xs.length ≤ cap
  let cost := fun xs => CuePool.upgradeCost prices (fixed ++ xs)
  let low := CuePool.upgradeCost prices fixed
  let high := cost offers
  let test := fun k => plan.canChooseCuesWithin through (.priced prices limits (low+k)) cap fixed offers
  let feasible := fun k => ∃ xs, valid xs ∧ cost xs ≤ low+k
  have check (k) : test k ↔ feasible k := by
    simp only [test,canChooseCuesWithin_iff,feasible,valid,FitsPools,CueConstraint.priced,
      CueConstraint.pools,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,id_eq,cost,and_assoc]
    grind
  have mono {a b : Nat} (ok : feasible a) (le : a ≤ b) : feasible b := by
    obtain ⟨xs,m,h⟩ := ok
    exact ⟨xs,m,Nat.le_trans h (Nat.add_le_add_left le _)⟩
  have spec := Threshold.find_spec test feasible check mono (high-low)
  unfold cheapestUpgradesWithin?
  dsimp only
  cases hit : Threshold.find? test (high-low) with
  | none =>
    rw [hit] at spec
    rintro ⟨xs,ok⟩
    have bound : cost xs ≤ high := CuePool.upgradeCost_sublist prices (ok.1.1.append_left fixed)
    exact spec _ (Nat.le_refl _) ⟨xs,ok,by omega⟩
  | some k =>
    rw [hit] at spec
    obtain ⟨⟨ys,v,le⟩,_,least⟩ := spec
    have best (zs) (ok : valid zs) : low+k ≤ cost zs := by
      have lower : low ≤ cost zs :=
        CuePool.upgradeCost_sublist prices (List.prefix_append fixed zs).sublist
      have := least (cost zs-low) ⟨zs,ok,by omega⟩
      omega
    have choice := plan.chooseCuesWhere_spec through (.priced prices limits (low+k)) fixed offers
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases eq : plan.chooseCuesWhere? through (.priced prices limits (low+k)) fixed offers with
    | none =>
      rw [eq] at choice
      apply False.elim
      apply choice ys v.1.1 v.1.2.1
      exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr v.1.2.2,decide_eq_true le⟩
    | some xs =>
      rw [eq] at choice
      obtain ⟨sub,pass,within,shortest⟩ := choice
      obtain ⟨fits,price⟩ := Bool.and_eq_true_iff.mp within
      have bound := shortest ys v.1.1 v.1.2.1
        (Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr v.1.2.2,decide_eq_true le⟩)
      have ok : valid xs := ⟨⟨sub,pass,List.all_eq_true.mp fits⟩,Nat.le_trans bound v.2⟩
      refine ⟨ok,Nat.le_antisymm (of_decide_eq_true price) (best xs ok),best,?_⟩
      intro zs m cheap
      exact shortest zs m.1.1 m.1.2.1 (Bool.and_eq_true_iff.mpr
        ⟨List.all_eq_true.mpr m.1.2.2,decide_eq_true cheap⟩)

/-- Minimize total upgrade cost, then the number of new cues. Fixed occurrences
contribute to demand, including any overloads they cause on their own. -/
def cheapestUpgrades? (plan : CuePlan E C I) (through : Nat)
    (prices : List (CuePool E C I × Charge)) (limits : List (CuePool E C I))
    (fixed offers : Timeline Nat (Cue E C I)) : Option (Nat × Timeline Nat (Cue E C I)) :=
  plan.cheapestUpgradesWithin? through prices limits offers.length fixed offers

theorem cheapestUpgrades_spec (plan : CuePlan E C I) (through : Nat)
    (prices : List (CuePool E C I × Charge)) (limits : List (CuePool E C I))
    (fixed offers : Timeline Nat (Cue E C I)) :
    let valid := plan.FitsPools through id limits fixed offers
    let cost := fun xs => CuePool.upgradeCost prices (fixed ++ xs)
    match plan.cheapestUpgrades? through prices limits fixed offers with
    | none => ¬ ∃ xs, valid xs
    | some (n,xs) => valid xs ∧ cost xs = n ∧
        (∀ ys, valid ys → n ≤ cost ys) ∧
        (∀ ys, valid ys → cost ys ≤ n → xs.length ≤ ys.length) := by
  have h := plan.cheapestUpgradesWithin_spec through prices limits offers.length fixed offers
  have eq (xs) : (plan.FitsPools through id limits fixed offers xs ∧ xs.length ≤ offers.length) ↔
      plan.FitsPools through id limits fixed offers xs :=
    ⟨And.left,fun v => ⟨v,v.1.length_le⟩⟩
  simpa only [cheapestUpgrades?,eq] using h

variable (plan : CuePlan E C I) (through : Nat)
  (prices : List (CuePool E C I × Charge)) (limits : List (CuePool E C I))
  (fixed offers : Timeline Nat (Cue E C I))

private def buildCurve (cap : Nat) : List (Nat × Timeline Nat (Cue E C I)) :=
  match hit : plan.cheapestUpgradesWithin? through prices limits cap fixed offers with
  | none => []
  | some (n,xs) =>
    (n,xs) :: if xs.length = 0 then [] else buildCurve (xs.length-1)
termination_by cap
decreasing_by
  have h := plan.cheapestUpgradesWithin_spec through prices limits cap fixed offers
  dsimp only at h
  rw [hit] at h
  have := h.1.2
  omega

private theorem buildCurve_spec (cap : Nat) :
    let rows := plan.buildCurve through prices limits fixed offers cap
    let valid := fun xs => plan.FitsPools through id limits fixed offers xs ∧ xs.length ≤ cap
    let cost := fun xs => CuePool.upgradeCost prices (fixed ++ xs)
    rows.Pairwise (fun p q => p.1 < q.1 ∧ q.2.length < p.2.length) ∧
    (∀ row ∈ rows, valid row.2 ∧ cost row.2 = row.1) ∧
    ∀ ys, valid ys → ∃ row ∈ rows, row.1 ≤ cost ys ∧ row.2.length ≤ ys.length := by
  have h := plan.cheapestUpgradesWithin_spec through prices limits cap fixed offers
  dsimp only at h ⊢
  rw [buildCurve]
  cases hit : plan.cheapestUpgradesWithin? through prices limits cap fixed offers with
  | none =>
    rw [hit] at h
    exact ⟨.nil,by simp,fun ys v => False.elim (h ⟨ys,v⟩)⟩
  | some pair =>
    obtain ⟨n,xs⟩ := pair
    rw [hit] at h
    obtain ⟨⟨ok,le⟩,price,best,shortest⟩ := h
    by_cases zero : xs.length = 0
    · simp only [ite_eq_left zero]
      exact ⟨by simp,List.forall_mem_cons.mpr ⟨⟨⟨ok,le⟩,price⟩,by simp⟩,
        fun ys v => ⟨(n,xs),by simp,best ys v,by simp [zero]⟩⟩
    simp only [ite_eq_right zero,List.pairwise_cons,List.forall_mem_cons]
    obtain ⟨order,sound,cover⟩ := buildCurve_spec (xs.length-1)
    refine ⟨⟨?_,order⟩,⟨⟨⟨ok,le⟩,price⟩,?_⟩,?_⟩
    · intro p mem
      obtain ⟨⟨v,small⟩,eq⟩ := sound p mem
      refine ⟨Nat.lt_of_not_ge ?_,by omega⟩
      intro cheaper
      have := shortest p.2 ⟨v,by omega⟩ (Nat.le_trans (Nat.le_of_eq eq) cheaper)
      omega
    · intro p mem
      obtain ⟨⟨v,small⟩,eq⟩ := sound p mem
      exact ⟨⟨v,by omega⟩,eq⟩
    · intro ys valid
      by_cases long : xs.length ≤ ys.length
      · exact ⟨(n,xs),by simp,best ys valid,long⟩
      obtain ⟨p,m,a,b⟩ := cover ys ⟨valid.1,by omega⟩
      exact ⟨p,List.mem_cons_of_mem _ m,a,b⟩
termination_by cap
decreasing_by omega

/-- The cheapest schedule and each price at which fewer new outputs become possible. -/
def upgradeCurve := plan.buildCurve through prices limits fixed offers offers.length

theorem upgradeCurve_spec :
    let rows := plan.upgradeCurve through prices limits fixed offers
    let valid := plan.FitsPools through id limits fixed offers
    let cost := fun xs => CuePool.upgradeCost prices (fixed ++ xs)
    rows.Pairwise (fun p q => p.1 < q.1 ∧ q.2.length < p.2.length) ∧
    (∀ row ∈ rows, valid row.2 ∧ cost row.2 = row.1) ∧
    ∀ ys, valid ys → ∃ row ∈ rows, row.1 ≤ cost ys ∧ row.2.length ≤ ys.length := by
  have eq (xs) : (plan.FitsPools through id limits fixed offers xs ∧ xs.length ≤ offers.length) ↔
      plan.FitsPools through id limits fixed offers xs :=
    ⟨And.left,fun v => ⟨v,v.1.length_le⟩⟩
  simpa only [upgradeCurve,eq] using
    plan.buildCurve_spec through prices limits fixed offers offers.length

/-- Build once to look up a shortest affordable schedule at many budgets. -/
def upgradeIndex :=
  BudgetIndex.build (fun row => row.2.length) Prod.fst
    (plan.upgradeCurve through prices limits fixed offers)

private theorem price_order {A : Type} {rows : List (Nat × List A)}
    (order : rows.Pairwise (fun p q => p.1 < q.1 ∧ q.2.length < p.2.length))
    {p q : Nat × List A} (hp : p ∈ rows) (hq : q ∈ rows)
    (le : q.2.length ≤ p.2.length) : p.1 ≤ q.1 := by
  induction rows with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp hp with rfl | inP
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (head q hq).1
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact False.elim (Nat.not_lt_of_ge le (head p inP).2)
      · exact ih tail inP hq

theorem upgradeIndex_spec (budget : Nat) :
    let valid := plan.FitsPools through id limits fixed offers
    let cost := fun xs => CuePool.upgradeCost prices (fixed ++ xs)
    match (plan.upgradeIndex through prices limits fixed offers).lookup budget with
    | none => ∀ ys, valid ys → budget < cost ys
    | some (n,xs) => valid xs ∧ cost xs = n ∧ n ≤ budget ∧
        ∀ ys, valid ys → cost ys ≤ budget →
          xs.length ≤ ys.length ∧ (ys.length = xs.length → n ≤ cost ys) := by
  let idx := plan.upgradeIndex through prices limits fixed offers
  obtain ⟨order,sound,cover⟩ := plan.upgradeCurve_spec through prices limits fixed offers
  have bound (ys) (v : plan.FitsPools through id limits fixed offers ys)
      (cheap : CuePool.upgradeCost prices (fixed ++ ys) ≤ budget) :
      (idx.lookup budget).any (fun row => row.2.length ≤ ys.length) := by
    obtain ⟨p,mem,le,len⟩ := cover ys v
    unfold idx upgradeIndex
    rw [BudgetIndex.lookup_any_le]
    exact List.any_eq_true.mpr ⟨p,mem,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true len,decide_eq_true (Nat.le_trans le cheap)⟩⟩
  dsimp only
  cases hit : idx.lookup budget with
  | none =>
    intro ys v
    apply Nat.lt_of_not_ge
    intro cheap
    have h := bound ys v cheap
    rw [hit] at h
    contradiction
  | some pair =>
    obtain ⟨n,xs⟩ := pair
    have found := hit
    unfold idx upgradeIndex at found
    rw [BudgetIndex.lookup_build] at found
    obtain ⟨mem,cheap⟩ := List.mem_filter.mp (List.minOn?_mem found)
    obtain ⟨v,eq⟩ := sound (n,xs) mem
    refine ⟨v,eq,of_decide_eq_true cheap,?_⟩
    intro ys ok le
    have h := bound ys ok le
    rw [hit] at h
    refine ⟨of_decide_eq_true h,?_⟩
    intro tie
    obtain ⟨p,m,price,len⟩ := cover ys ok
    exact Nat.le_trans (price_order order mem m (Nat.le_trans len (Nat.le_of_eq tie))) price

/-- Budget ranges with the actual charge and additions. A range with no
affordable choice carries none. The final range has no upper bound. -/
def upgradeBands :=
  Band.fromThresholds Prod.fst (plan.upgradeCurve through prices limits fixed offers)

theorem upgradeBands_partitioned :
    Band.partitioned (plan.upgradeBands through prices limits fixed offers) :=
  Band.fromThresholds_partitioned _ _
    ((plan.upgradeCurve_spec through prices limits fixed offers).1.imp
      fun h => Nat.le_of_lt h.1)

theorem upgradeBands_resolve (budget : Nat) :
    Band.resolve (plan.upgradeBands through prices limits fixed offers)
        (plan.upgradeBands_partitioned through prices limits fixed offers) budget =
      (plan.upgradeIndex through prices limits fixed offers).lookup budget := by
  have order := (plan.upgradeCurve_spec through prices limits fixed offers).1
  unfold upgradeIndex upgradeBands
  rw [BudgetIndex.lookup_decreasing _ _ _ (order.imp fun h => h.2)]
  exact Band.resolve_fromThresholds Prod.fst _ (order.imp fun h => Nat.le_of_lt h.1) _

end CuePlan
end Gamelib
