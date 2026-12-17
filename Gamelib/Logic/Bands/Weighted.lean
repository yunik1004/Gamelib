import Gamelib.Logic.Bands.Coverage
import Gamelib.Logic.Bands.Fitting
import Gamelib.Core.Memo
import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.Foundation.Sum

/-! Optimize independent range settings by the total weight of satisfied rows. -/

namespace Gamelib.Band

variable {K O : Type} (weight : O → Nat) (limits : List (K × Band O))

/-- Sum the weight of every satisfied occurrence, including duplicate rows. -/
def satisfiedWeight (values : K → Nat) : Nat :=
  sumBy (fun p => if p.2.accepts (values p.1) then weight p.2.output else 0) limits

theorem satisfiedWeight_perm {xs ys : List (K × Band O)} (perm : xs.Perm ys) (values : K → Nat) :
    satisfiedWeight weight xs values = satisfiedWeight weight ys values := by
  unfold satisfiedWeight sumBy
  exact (perm.map _).sum_nat

theorem satisfiedWeight_one (values : K → Nat) :
    satisfiedWeight (fun _ => 1) limits values =
      limits.countP (fun p => p.2.accepts (values p.1)) := by
  induction limits with
  | nil => rfl
  | cons p xs ih =>
    cases h : p.2.accepts (values p.1) <;> simp [satisfiedWeight,h] at ih ⊢ <;> omega

variable [DecidableEq K]

private def hits (k : K) (n : Nat) :=
  acceptedWeight weight (atKey limits k) n

private theorem change_key (k : K) (f g : K → Nat) (same : ∀ j, j ≠ k → f j = g j) :
    satisfiedWeight weight limits f + hits weight limits k (g k) =
      satisfiedWeight weight limits g + hits weight limits k (f k) := by
  induction limits with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨j,r⟩ := p
    by_cases eq : j = k
    · subst j
      simp [satisfiedWeight,hits,acceptedWeight,atKey] at ih ⊢
      omega
    · simp [satisfiedWeight,hits,acceptedWeight,atKey,eq,same j eq] at ih ⊢
      omega

variable [Hashable K]

/-- Pick the least value maximizing the satisfied weight for each key. Missing keys yield zero. -/
@[noinline] def bestWeightedSettings : Memoized K Nat :=
  let table := (groupValuesByKey Prod.fst Prod.snd limits).map (fun _ rows => bestWeightedValue weight rows)
  ⟨fun k => table.getD k 0⟩

@[simp] theorem bestWeightedSettings_eq (k : K) :
    (bestWeightedSettings weight limits).run k = bestWeightedValue weight (atKey limits k) := by
  have h : (groupValuesByKey Prod.fst Prod.snd limits).getD k [] = atKey limits k :=
    groupValuesByKey_snd limits k
  rw [← h]
  simp only [bestWeightedSettings, Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_map]
  cases (groupValuesByKey Prod.fst Prod.snd limits)[k]? with
  | none => exact (Nat.eq_zero_of_le_zero ((bestWeightedValue_spec weight ([] : List (Band O)) 0).2 rfl)).symm
  | some => rfl

/-- No other assignment satisfies a greater total weight. -/
theorem bestWeightedSettings_spec (values : K → Nat) :
    satisfiedWeight weight limits values ≤
      satisfiedWeight weight limits (bestWeightedSettings weight limits).run := by
  let update := fun (ks : List K) (k : K) =>
    if k ∈ ks then (bestWeightedSettings weight limits).run k else values k
  have improve (ks : List K) :
      satisfiedWeight weight limits values ≤ satisfiedWeight weight limits (update ks) := by
    induction ks with
    | nil => simp [update]
    | cons k ks ih =>
      let f := update ks
      let g := update (k::ks)
      have step := change_key weight limits k f g (by intro j ne; simp [g,f,update,ne])
      have localBest : hits weight limits k (f k) ≤ hits weight limits k (g k) := by
        have eq : g k = bestWeightedValue weight (atKey limits k) := by simp [g,update]
        rw [eq]
        exact (bestWeightedValue_spec weight _ _).1
      exact Nat.le_trans ih (show satisfiedWeight weight limits f ≤ satisfiedWeight weight limits g by omega)
  refine Nat.le_trans (improve (limits.map Prod.fst)) ?_
  apply Nat.le_of_eq
  simp only [satisfiedWeight,sumBy_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p mem
  simp [update, List.mem_map_of_mem (f := Prod.fst) mem]

/-- Among assignments with maximum total weight, the selected value is least at every key. -/
theorem bestWeightedSettings_le_of_eq (values : K → Nat)
    (tie : satisfiedWeight weight limits values =
      satisfiedWeight weight limits (bestWeightedSettings weight limits).run) (k : K) :
    (bestWeightedSettings weight limits).run k ≤ values k := by
  let update := fun j => if j = k then (bestWeightedSettings weight limits).run k else values j
  have step := change_key weight limits k values update (by intro j ne; simp [update,ne])
  have bound := bestWeightedSettings_spec weight limits update
  rw [← tie] at bound
  have eq : update k = bestWeightedValue weight (atKey limits k) := by simp [update]
  rw [eq] at step
  unfold hits at step
  rw [bestWeightedSettings_eq]
  obtain ⟨le,least⟩ := bestWeightedValue_spec weight (atKey limits k) (values k)
  exact least (by omega)

end Gamelib.Band
