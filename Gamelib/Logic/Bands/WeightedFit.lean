import Gamelib.Core.Grouping.Memo
import Gamelib.Core.Memo
import Gamelib.Logic.Bands.Indexed
import Gamelib.Logic.Bands.Weighted
import Gamelib.Logic.Bands.Restrict

/-! Preserve required ranges while maximizing the total weight of satisfied optional rows. -/

namespace Gamelib.Band

variable {K R O : Type} [DecidableEq K] [Hashable K]
  (weight : O → Nat) (required : List (K × Band R)) (optional : List (K × Band O))

private def restrictedRows := (restrictBy required).runMany optional

/-- Satisfy every required row and maximize total optional weight. The weight
function reads the output of each optional row. Zero weights contribute nothing.
Among equally scoring legal assignments, choose the least value at every key.
Conflicts among required rows follow the order of `fitIndexed`. Compiled code
checks those rows before scoring any preferences. -/
def fitWeighted : Except (K × Band R × Band R) (Memoized K Nat) :=
  let target := bestWeightedSettings weight (restrictedRows required optional)
  match fitIndexed required target.run with
  | .error bad => .error bad
  | .ok values => .ok ⟨values⟩

/-- The conflicting key and both witnesses depend only on the required rows. -/
theorem fitWeighted_error_iff (bad : K × Band R × Band R) :
    fitWeighted weight required optional = .error bad ↔
      feasibleRangesIndexed required = .error bad := by
  simp only [fitWeighted,fitIndexed]
  cases feasibleRangesIndexed required <;> simp [bind,Except.bind,pure,Except.pure]

-- Keep the two stages polymorphic so specialization cannot move the
-- construction of a scenario's table inside its per-key lookup.
@[noinline, nospecialize] private def staged {A B C : Type} (build : A → B) (read : B → C) :
    Memoized A C := ⟨fun input => read (build input)⟩

/-- Check the required rows once and share their intersections across several
lists of optional rows. Each `run` scores a new list and returns a lookup
for that scenario. It fits each requested key against the shared table. -/
@[noinline] def prepareWeighted :
    Except (K × Band R × Band R) (Memoized (List (K × Band O)) (Memoized K Nat)) :=
  match feasibleRangesIndexed required with
  | .error bad => .error bad
  | .ok ranges =>
    let table := firstByKey Prod.fst Prod.snd ranges
    .ok (staged
      (fun rows => (table,bestWeightedSettings weight ((Internal.restrictTable table).runMany rows)))
      (fun data => Internal.projectRanges data.2.run data.1))

/-- Preparation reports the same conflict as the required range check. -/
theorem prepareWeighted_error_iff (bad : K × Band R × Band R) :
    prepareWeighted weight required = .error bad ↔
      feasibleRangesIndexed required = .error bad := by
  unfold prepareWeighted
  cases feasibleRangesIndexed required <;> simp

private def fitWeightedFast : Except (K × Band R × Band R) (Memoized K Nat) :=
  match prepareWeighted weight required with
  | .error bad => .error bad
  | .ok prepared => .ok (prepared.run optional)

@[csimp] private theorem fitWeighted_fast : @fitWeighted = @fitWeightedFast := by
  funext K R O instEq instHash weight required optional
  simp only [fitWeighted,fitIndexed,fitWeightedFast,prepareWeighted]
  cases h : feasibleRangesIndexed required with
  | error => rfl
  | ok ranges =>
    simp only [bind,Except.bind,pure,Except.pure,staged,Internal.projectRanges_eq]
    have eq := Internal.restrictRanges_eq (O := O) required h
    unfold Internal.restrictRanges at eq
    rw [eq]
    rfl

/-- Each prepared result agrees on every key with fitting that list directly. -/
theorem prepareWeighted_ok {prepared}
    (h : prepareWeighted weight required = .ok prepared) (rows : List (K × Band O)) :
    fitWeighted weight required rows = .ok (prepared.run rows) := by
  rw [fitWeighted_fast]
  simp only [fitWeightedFast,h]

private theorem legal_weight (f : K → Nat)
    (ok : ∀ k r, (k,r) ∈ required → r.accepts (f k)) :
    satisfiedWeight weight (restrictedRows required optional) f =
      satisfiedWeight weight optional f := by
  simp only [satisfiedWeight,restrictedRows,Memoized.runMany_eq,sumBy_eq,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,restrictBy_key,restrictBy_output,restrictBy_accepts,
    and_iff_left (ok p.1)]

-- Fitting changes only keys where the target satisfies no restricted row.
private theorem fitted_weight (target values : K → Nat)
    (fixed : ∀ k, (∀ r, (k,r) ∈ required → r.accepts (target k)) → target k = values k) :
    satisfiedWeight weight (restrictedRows required optional) target ≤
      satisfiedWeight weight optional values := by
  simp only [satisfiedWeight,restrictedRows,Memoized.runMany_eq,sumBy_eq,List.map_map]
  induction optional with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply]
    change (if ((restrictBy required).run p).2.accepts (target p.1) then weight p.2.output else 0) + _ ≤ _
    apply Nat.add_le_add _ ih
    by_cases hit : ((restrictBy required).run p).2.accepts (target p.1)
    · rw [ite_eq_left hit]
      obtain ⟨yes,legal⟩ := (restrictBy_accepts required p _).mp hit
      rw [← fixed p.1 legal,ite_eq_left yes]
      exact Nat.le_refl _
    · rw [ite_eq_right hit]
      exact Nat.zero_le _

private theorem fitWeighted_bounds :
    match fitWeighted weight required optional with
    | .error (k,a,b) => (k,a) ∈ required ∧ (k,b) ∈ required ∧
        ∀ n, ¬ (a.accepts n ∧ b.accepts n)
    | .ok result =>
      (∀ k r, (k,r) ∈ required → r.accepts (result.run k)) ∧
      ∀ f : K → Nat, (∀ k r, (k,r) ∈ required → r.accepts (f k)) →
        satisfiedWeight weight optional f ≤ satisfiedWeight weight optional result.run ∧
        (satisfiedWeight weight optional f = satisfiedWeight weight optional result.run →
          ∀ k, result.run k ≤ f k) := by
  let rows := restrictedRows required optional
  let target := (bestWeightedSettings weight rows).run
  have spec := fit_spec required target
  simp only [fitWeighted]
  rw [fitIndexed_eq]
  cases h : fit required target with
  | error bad =>
    rw [h] at spec
    exact spec
  | ok values =>
    rw [h] at spec
    refine ⟨spec.1,fun f ok => ?_⟩
    have fixed (k : K) (legal : ∀ r, (k,r) ∈ required → r.accepts (target k)) :
        target k = values k := by
      apply Classical.byContradiction
      intro ne
      have := spec.2 k (target k) legal ne
      omega
    have lower := fitted_weight weight required optional target values fixed
    have upper := bestWeightedSettings_spec weight rows f
    rw [← legal_weight weight required optional f ok]
    refine ⟨Nat.le_trans upper lower,fun tie k => ?_⟩
    have eq : satisfiedWeight weight rows f = satisfiedWeight weight rows target :=
      Nat.le_antisymm upper (Nat.le_trans lower (Nat.le_of_eq tie.symm))
    have small : target k ≤ f k := bestWeightedSettings_le_of_eq weight rows f eq k
    change values k ≤ f k
    by_cases same : f k = values k
    · exact Nat.le_of_eq same.symm
    have := spec.2 k (f k) (ok k) same
    omega

/-- An error witnesses incompatible required rows. On success no assignment
satisfying all required rows achieves a greater optional weight. -/
theorem fitWeighted_spec :
    match fitWeighted weight required optional with
    | .error (k,a,b) => (k,a) ∈ required ∧ (k,b) ∈ required ∧
        ∀ n, ¬ (a.accepts n ∧ b.accepts n)
    | .ok result =>
      (∀ k r, (k,r) ∈ required → r.accepts (result.run k)) ∧
      ∀ f : K → Nat, (∀ k r, (k,r) ∈ required → r.accepts (f k)) →
        satisfiedWeight weight optional f ≤ satisfiedWeight weight optional result.run := by
  have bounds := fitWeighted_bounds weight required optional
  cases h : fitWeighted weight required optional with
  | error bad =>
    rw [h] at bounds
    exact bounds
  | ok result =>
    rw [h] at bounds
    exact ⟨bounds.1,fun f ok => (bounds.2 f ok).1⟩

/-- A legal assignment with the same total weight cannot be smaller at any key.
This also covers keys with no positive-weight preferences. -/
theorem fitWeighted_le_of_eq {result : Memoized K Nat}
    (fit : fitWeighted weight required optional = .ok result) (f : K → Nat)
    (ok : ∀ k r, (k,r) ∈ required → r.accepts (f k))
    (tie : satisfiedWeight weight optional f = satisfiedWeight weight optional result.run)
    (k : K) : result.run k ≤ f k := by
  have bounds := fitWeighted_bounds weight required optional
  rw [fit] at bounds
  exact (bounds.2 f ok).2 tie k

/-- Optional rows cannot turn a feasible required table into an error. -/
theorem fitWeighted_ok_iff :
    (∃ result, fitWeighted weight required optional = .ok result) ↔ Feasible required := by
  have spec := fitWeighted_spec weight required optional
  cases h : fitWeighted weight required optional with
  | ok result =>
    rw [h] at spec
    exact ⟨fun _ => ⟨result.run,spec.1⟩,fun _ => ⟨result,rfl⟩⟩
  | error bad =>
    obtain ⟨k,a,b⟩ := bad
    rw [h] at spec
    constructor
    · rintro ⟨_,h⟩
      contradiction
    · rintro ⟨f,ok⟩
      exact (spec.2.2 (f k) ⟨ok k a spec.1,ok k b spec.2.1⟩).elim

section Permutation

variable {required optional} {required' : List (K × Band R)} {optional' : List (K × Band O)}

private theorem fitWeighted_reorder (pr : required.Perm required') (po : optional.Perm optional')
    (result : Memoized K Nat) (fit : fitWeighted weight required optional = .ok result) :
    fitWeighted weight required' optional' = .ok result := by
  have left := fitWeighted_bounds weight required optional
  rw [fit] at left
  have legal : ∀ k r, (k,r) ∈ required' → r.accepts (result.run k) :=
    fun k r h => left.1 k r (pr.mem_iff.mpr h)
  obtain ⟨other,h⟩ := (fitWeighted_ok_iff weight required' optional').mpr ⟨result.run,legal⟩
  have right := fitWeighted_bounds weight required' optional'
  rw [h] at right
  have a := left.2 other.run (fun k r m => right.1 k r (pr.mem_iff.mp m))
  have b := right.2 result.run legal
  rw [← satisfiedWeight_perm weight po,← satisfiedWeight_perm weight po] at b
  have tie := Nat.le_antisymm a.1 b.1
  have same : other.run = result.run := by
    funext k
    exact Nat.le_antisymm (b.2 tie.symm k) (a.2 tie k)
  rw [h]
  exact congrArg Except.ok (congrArg Memoized.mk same)

/-- Reordering either list preserves the entire successful lookup. Error
witnesses may change because required conflicts follow declaration order. -/
theorem fitWeighted_perm (pr : required.Perm required') (po : optional.Perm optional')
    (result : Memoized K Nat) :
    fitWeighted weight required optional = .ok result ↔
      fitWeighted weight required' optional' = .ok result :=
  ⟨fitWeighted_reorder weight pr po result,fitWeighted_reorder weight pr.symm po.symm result⟩

end Permutation

end Gamelib.Band
