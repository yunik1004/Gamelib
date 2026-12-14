import Gamelib.Verification.Assignment.Basic

namespace Gamelib.Assignment

variable {A : Type}

section Path
variable (cost : Option A → A → Option Nat)

/-- Charge the first choice from `none` and each later choice from its predecessor.
An absent charge forbids that transition. -/
def pathCost (prev : Option A) : List A → Option Nat
  | [] => some 0
  | a :: rest => do
    let step ← cost prev a
    return step + (← pathCost (some a) rest)

private def cheapest : List (List A × Nat) → Option (List A × Nat)
  | [] => none
  | x :: rest =>
    match cheapest rest with
    | none => some x
    | some y => if x.2 ≤ y.2 then some x else some y

private theorem cheapest_spec (xs : List (List A × Nat)) :
    match cheapest xs with
    | none => xs = []
    | some x => x ∈ xs ∧ ∀ y ∈ xs, x.2 ≤ y.2 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [cheapest]
    cases h : cheapest rest <;> rw [h] at ih
    · subst rest; simp
    · rename_i y
      obtain ⟨mem,le⟩ := ih
      by_cases lt : x.2 ≤ y.2
      · simp [lt]
        exact fun z n m => Nat.le_trans lt (le (z,n) m)
      · simp [lt,mem,Nat.le_of_not_ge lt]
        exact fun z n m => le (z,n) m

-- Each suffix stores one best continuation per first choice. Its incoming cost
-- only depends on that choice and the preceding item.
private def quotePath (prev : Option A) (p : List A × Nat) : Option (List A × Nat) :=
  match p.1 with
  | [] => some p
  | a :: _ => (cost prev a).map fun step => (p.1,step + p.2)

private def bestFrom (prev : Option A) (paths : List (List A × Nat)) :=
  cheapest (paths.filterMap (quotePath cost prev))

private def extendPaths (row : List A) (paths : List (List A × Nat)) :=
  row.filterMap fun a =>
    (bestFrom cost (some a) paths).map fun p => (a :: p.1,p.2)

private def paths (rows : List (List A)) :=
  rows.foldr (extendPaths cost) [([],0)]

private theorem bestFrom_spec (rows : List (List A)) (prev : Option A) :
    let best := bestFrom cost prev (paths cost rows)
    (∀ xs n, best = some (xs,n) → Picks rows xs ∧ pathCost cost prev xs = some n) ∧
    ∀ xs n, Picks rows xs → pathCost cost prev xs = some n →
      ∃ ys m, best = some (ys,m) ∧ m ≤ n := by
  induction rows generalizing prev with
  | nil =>
    simp [paths,bestFrom,quotePath,cheapest]
    refine ⟨⟨trivial,rfl⟩,?_⟩
    intro xs n pick
    cases xs <;> simp_all [Picks,pathCost]
    exact fun _ => ⟨[],n,⟨rfl,rfl⟩,Nat.le_refl _⟩
  | cons row rest ih =>
    let options := (extendPaths cost row (paths cost rest)).filterMap (quotePath cost prev)
    have member (xs : List A) (n : Nat) : (xs,n) ∈ options ↔
        ∃ a ∈ row, ∃ ys m step,
          bestFrom cost (some a) (paths cost rest) = some (ys,m) ∧ cost prev a = some step ∧
          xs = a :: ys ∧ n = step + m := by
      simp only [options,extendPaths,List.mem_filterMap,Option.map_eq_some_iff]
      constructor
      · rintro ⟨_,⟨a,mem,⟨ys,m⟩,hit,rfl⟩,eq⟩
        simp [quotePath] at eq
        obtain ⟨step,ok,rfl,rfl⟩ := eq
        exact ⟨a,mem,ys,m,step,hit,ok,rfl,rfl⟩
      · rintro ⟨a,mem,ys,m,step,hit,ok,rfl,rfl⟩
        exact ⟨_,⟨a,mem,⟨ys,m⟩,hit,rfl⟩,by simp [quotePath,ok]⟩
    have spec := cheapest_spec options
    constructor
    · intro xs n hit
      change cheapest options = some (xs,n) at hit
      rw [hit] at spec
      obtain ⟨a,mem,ys,m,step,tail,ok,rfl,rfl⟩ := (member xs n).mp spec.1
      obtain ⟨pick,paid⟩ := (ih (some a)).1 _ _ tail
      exact ⟨⟨mem,pick⟩,by simp [pathCost,ok,paid]⟩
    · intro xs n pick paid
      cases xs with
      | nil => contradiction
      | cons a xs =>
        simp only [pathCost,bind,pure,Option.bind_eq_some_iff] at paid
        obtain ⟨step,ok,m,tail,eq⟩ := paid
        have sum : step + m = n := Option.some.inj eq
        obtain ⟨ys,k,hit,le⟩ := (ih (some a)).2 _ _ pick.2 tail
        have mem := (member (a :: ys) (step+k)).mpr ⟨a,pick.1,ys,k,step,hit,ok,rfl,rfl⟩
        cases h : cheapest options with
        | none => rw [h] at spec; simp [spec] at mem
        | some p =>
          rw [h] at spec
          exact ⟨p.1,p.2,h,Nat.le_trans (spec.2 _ mem) (by omega)⟩

/-- Choose one item per row with minimum total transition cost. -/
def cheapestPath (rows : List (List A)) :=
  bestFrom cost none (paths cost rows)

theorem cheapestPath_spec (rows : List (List A)) :
    match cheapestPath cost rows with
    | none => ∀ xs, Picks rows xs → pathCost cost none xs = none
    | some (xs,n) => Picks rows xs ∧ pathCost cost none xs = some n ∧
        ∀ ys m, Picks rows ys → pathCost cost none ys = some m → n ≤ m := by
  have h := bestFrom_spec cost rows none
  change (∀ xs n, cheapestPath cost rows = some (xs,n) → _) ∧
    (∀ xs n, _ → _ → ∃ ys m, cheapestPath cost rows = some (ys,m) ∧ m ≤ n) at h
  cases hit : cheapestPath cost rows with
  | none =>
    intro xs pick
    cases paid : pathCost cost none xs with
    | none => rfl
    | some n =>
      obtain ⟨_,_,eq,_⟩ := h.2 _ _ pick paid
      rw [hit] at eq
      contradiction
  | some p =>
    obtain ⟨xs,n⟩ := p
    obtain ⟨pick,paid⟩ := h.1 _ _ hit
    refine ⟨pick,paid,fun ys m good price => ?_⟩
    obtain ⟨_,_,eq,le⟩ := h.2 _ _ good price
    rw [hit] at eq
    cases eq
    exact le

end Path

end Gamelib.Assignment
