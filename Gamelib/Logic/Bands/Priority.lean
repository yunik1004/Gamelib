import Gamelib.Logic.Bands.Optimal
import Gamelib.Logic.Bands.WeightedFit

/-! Fit required ranges with one vote per optional row. -/

namespace Gamelib.Band

variable {K R O : Type} [DecidableEq K] [Hashable K]
  (required : List (K × Band R)) (optional : List (K × Band O))

/-- Satisfy every required row and reject as few optional rows as possible.
Each optional occurrence counts once. A conflict among required rows follows
the key and row order of `fitIndexed`. Unlisted keys return zero. -/
def fitRequired : Except (K × Band R × Band R) (Memoized K Nat) :=
  fitWeighted (fun _ => 1) required optional

theorem fitRequired_error_iff (bad : K × Band R × Band R) :
    fitRequired required optional = .error bad ↔ feasibleRangesIndexed required = .error bad :=
  fitWeighted_error_iff (fun _ => 1) required optional bad

/-- An error witnesses incompatible required rows. On success no assignment
satisfying all required rows rejects fewer optional rows. -/
theorem fitRequired_spec :
    match fitRequired required optional with
    | .error (k,a,b) => (k,a) ∈ required ∧ (k,b) ∈ required ∧
        ∀ n, ¬ (a.accepts n ∧ b.accepts n)
    | .ok result =>
      (∀ k r, (k,r) ∈ required → r.accepts (result.run k)) ∧
      ∀ f : K → Nat, (∀ k r, (k,r) ∈ required → r.accepts (f k)) →
        (rejectedIndices optional result.run).length ≤ (rejectedIndices optional f).length := by
  have spec := fitWeighted_spec (fun _ => 1) required optional
  unfold fitRequired
  cases h : fitWeighted (fun _ => 1) required optional with
  | error bad =>
    rw [h] at spec
    exact spec
  | ok result =>
    rw [h] at spec
    refine ⟨spec.1,fun f ok => ?_⟩
    have := spec.2 f ok
    have := rejectedIndices_length_add_weight optional f
    have := rejectedIndices_length_add_weight optional result.run
    omega

/-- Optional rows cannot turn a feasible required table into an error. -/
theorem fitRequired_ok_iff :
    (∃ result, fitRequired required optional = .ok result) ↔ Feasible required := by
  exact fitWeighted_ok_iff (fun _ => 1) required optional

/-- The chosen assignment minimizes each key among legal assignments with
the same number of rejected optional rows. -/
theorem fitRequired_le_of_eq {result : Memoized K Nat}
    (fit : fitRequired required optional = .ok result) (f : K → Nat)
    (ok : ∀ k r, (k,r) ∈ required → r.accepts (f k))
    (tie : (rejectedIndices optional f).length = (rejectedIndices optional result.run).length)
    (k : K) : result.run k ≤ f k := by
  apply fitWeighted_le_of_eq (fun _ => 1) required optional fit f ok _ k
  have := rejectedIndices_length_add_weight optional f
  have := rejectedIndices_length_add_weight optional result.run
  omega

variable {required optional}

theorem fitRequired_perm {required' : List (K × Band R)} {optional' : List (K × Band O)}
    (pr : required.Perm required') (po : optional.Perm optional') (result : Memoized K Nat) :
    fitRequired required optional = .ok result ↔ fitRequired required' optional' = .ok result :=
  fitWeighted_perm (fun _ => 1) pr po result

end Gamelib.Band
