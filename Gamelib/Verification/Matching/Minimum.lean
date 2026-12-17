import Gamelib.Verification.Matching.Basic
import Gamelib.Verification.Assignment.Optimization.Minimum

namespace Gamelib

namespace Matching
variable (m : Matching)

variable (link : PairCheck)

private def indexed : List (List Nat) → Nat → List (List (Nat × Nat))
  | [], _ => []
  | row :: rows, i => (row.map fun x => (x,i)) :: indexed rows (i+1)

private theorem picks_indexed (rows : List (List Nat)) (i : Nat) (xs : List (Nat × Nat)) :
    Assignment.Picks (indexed rows i) xs ↔
      eligible rows (xs.map Prod.fst) ∧ xs = (xs.map Prod.fst).zipIdx i := by
  induction rows generalizing i xs with
  | nil => cases xs <;> simp [indexed,Assignment.Picks,eligible]
  | cons row rows ih =>
    cases xs with
    | nil => simp [indexed,Assignment.Picks,eligible]
    | cons p xs =>
      obtain ⟨x,j⟩ := p
      simp [indexed,Assignment.Picks,eligible,List.zipIdx_cons,ih]
      grind

private def quotas : List (Assignment.CountRule (Nat × Nat)) :=
  m.bounds.zipIdx.map fun (bound,i) => ⟨fun p => p.1 == i,bound⟩

private theorem quotas_iff (xs : List (Nat × Nat)) :
    (∀ r ∈ m.quotas, r.accepts xs) ↔
      ∀ i < m.bounds.length, m.minimum i ≤ (xs.map Prod.fst).count i ∧
        (xs.map Prod.fst).count i ≤ m.maximum i := by
  simp only [quotas,List.forall_mem_map,Assignment.CountRule.accepts,decide_eq_true_eq,
    Interval.contains,List.count_eq_countP,List.countP_map,Function.comp_def]
  constructor
  · intro h i hi
    have ok := h (m.bounds[i],i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
    simpa [minimum,maximum,hi] using ok
  · rintro h ⟨bound,i⟩ mem
    have atIndex : m.bounds[i]? = some bound := List.mem_zipIdx_iff_getElem?.mp mem
    simpa [minimum,maximum,atIndex] using h i (List.getElem?_eq_some_iff.mp atIndex).choose

private theorem indexed_iff (xs : List (Nat × Nat)) :
    (Assignment.Valid link (indexed m.choices 0) xs ∧
      (∀ r ∈ m.quotas, r.accepts xs) ∧ m.valid) ↔
      m.acceptsPairs link (xs.map Prod.fst) ∧ xs = (xs.map Prod.fst).zipIdx := by
  simp only [Assignment.Valid,picks_indexed,quotas_iff,acceptsPairs,accepts,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,List.mem_range]
  grind

private def ownerObjective (cost lower : List Nat → Nat)
    (bound : ∀ pre rest, lower pre ≤ cost (pre ++ rest)) :
    Assignment.Objective (Nat × Nat) where
  score xs := cost (xs.map Prod.fst)
  bound rev _ := lower (rev.reverse.map Prod.fst)
  lower rev := by
    intro rows xs _
    rw [List.map_append]
    exact bound _ _

/-- Discard a branch when the lower bound on its prefix cannot improve
the best complete assignment. Both functions see owners in input order. -/
def minimizePairsWith (cost lower : List Nat → Nat)
    (bound : ∀ pre rest, lower pre ≤ cost (pre ++ rest)) : Option (List Nat × Nat) :=
  if m.valid then
    (Assignment.minimizeWithin link (indexed m.choices 0) m.quotas []
      (ownerObjective cost lower bound)).map fun (xs,n) => (xs.map Prod.fst,n)
  else none

theorem minimizePairsWith_spec (cost lower : List Nat → Nat)
    (bound : ∀ pre rest, lower pre ≤ cost (pre ++ rest)) :
    match m.minimizePairsWith link cost lower bound with
    | none => ∀ xs, ¬ m.acceptsPairs link xs
    | some (xs,n) => m.acceptsPairs link xs ∧ n = cost xs ∧
        ∀ ys, m.acceptsPairs link ys → n ≤ cost ys := by
  unfold minimizePairsWith
  by_cases valid : m.valid
  · rw [ite_eq_left valid]
    let objective := ownerObjective cost lower bound
    have spec := Assignment.minimizeWithin_spec link (indexed m.choices 0) m.quotas []
      objective (fun _ => true)
    have iff (xs : List (Nat × Nat)) :
        (Assignment.Valid link (indexed m.choices 0) xs ∧ (∀ r ∈ m.quotas, r.accepts xs)) ↔
        m.acceptsPairs link (xs.map Prod.fst) ∧ xs = (xs.map Prod.fst).zipIdx := by
      simpa only [valid,and_true] using m.indexed_iff link xs
    dsimp only at spec
    cases h : Assignment.minimizeWithin link (indexed m.choices 0) m.quotas [] objective
        (fun _ => true) with
    | none =>
      rw [h] at spec
      intro xs ok
      apply spec xs.zipIdx
      simp [iff,ok]
    | some p =>
      obtain ⟨xs,n⟩ := p
      rw [h] at spec
      refine ⟨(iff xs).mp ⟨spec.1.1,spec.1.2.1⟩ |>.1,spec.2.1,?_⟩
      intro ys ok
      have best := spec.2.2 ys.zipIdx (by simp [iff,ok])
      simpa [objective,ownerObjective] using best
  · rw [ite_eq_right valid]
    simp [acceptsPairs,accepts,valid]

/-- Minimize a cost on complete owner lists. Check pair constraints at each choice
and prune rows that cannot meet the counts. Keep the first assignment on ties. -/
def minimizePairs (cost : List Nat → Nat) : Option (List Nat × Nat) :=
  m.minimizePairsWith link cost (fun _ => 0) (fun _ _ => Nat.zero_le _)

theorem minimizePairs_spec (cost : List Nat → Nat) :
    match m.minimizePairs link cost with
    | none => ∀ xs, ¬ m.acceptsPairs link xs
    | some (xs,n) => m.acceptsPairs link xs ∧ n = cost xs ∧
        ∀ ys, m.acceptsPairs link ys → n ≤ cost ys := by
  exact m.minimizePairsWith_spec link cost (fun _ => 0) (fun _ _ => Nat.zero_le _)

end Matching
end Gamelib
