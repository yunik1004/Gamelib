namespace Gamelib

/-- A reusable search over choices with natural-number prices and resource usage. -/
structure BudgetIndex (α : Type) where
  private mk ::
  /-- Least feasible budget, or none for an empty collection. -/
  minimum : Option Nat
  /-- First eligible item in the index priority order. -/
  lookup : Nat → Option α

namespace BudgetIndex
variable {α : Type}

-- The left subtree wins whenever it contains any affordable choice.
private def join (l r : BudgetIndex α) : BudgetIndex α :=
  match l.minimum, r.minimum with
  | none, _ => r
  | _, none => l
  | some x, some y => ⟨some (min x y),fun budget =>
      if x ≤ budget then l.lookup budget else r.lookup budget⟩

private def tree (usage : α → Nat) (xs : List α) : BudgetIndex α :=
  match xs with
  | [] => ⟨none,fun _ => none⟩
  | [a] =>
    let required := usage a
    ⟨some required,fun budget => if required ≤ budget then some a else none⟩
  | a::b::rest =>
    let xs := a::b::rest
    let mid := xs.length / 2
    join (tree usage (xs.take mid)) (tree usage (xs.drop mid))
termination_by xs.length
decreasing_by all_goals simp <;> omega

private def Correct (usage : α → Nat) (xs : List α) (i : BudgetIndex α) :=
  ∀ b : Nat, (i.minimum.any (· ≤ b) = true ↔ (i.lookup b).isSome) ∧
    i.lookup b = xs.find? (fun a => usage a ≤ b)

private theorem join_correct {usage : α → Nat} {xs ys : List α} {l r : BudgetIndex α}
    (left : Correct usage xs l) (right : Correct usage ys r) :
    Correct usage (xs ++ ys) (join l r) := by
  intro b
  obtain ⟨hl,el⟩ := left b
  obtain ⟨hr,er⟩ := right b
  rw [List.find?_append,← el,← er]
  cases a : l.minimum <;> cases c : r.minimum <;>
    cases d : l.lookup b <;> cases e : r.lookup b <;>
    simp [join,a,c,d,e,Option.or] at hl hr ⊢ <;> grind

private theorem tree_correct (usage : α → Nat) (xs : List α) :
    Correct usage xs (tree usage xs) := by
  induction xs using tree.induct usage with
  | case1 => simp [tree,Correct]
  | case2 a =>
    intro b
    rw [tree]
    by_cases h : usage a ≤ b <;> simp [h]
  | case3 a b rest xs mid left right =>
    rw [tree]
    simpa only [List.take_append_drop] using join_correct left right

/-- Keep input priority and return the first item within the inclusive limit. -/
def inOrder (usage : α → Nat) (xs : List α) := tree usage xs

theorem lookup_inOrder (usage : α → Nat) (xs : List α) (budget : Nat) :
    (inOrder usage xs).lookup budget = xs.find? (fun a => usage a ≤ budget) :=
  (tree_correct usage xs budget).2

private def before (price : α → Nat) (a b : α) := decide (price a ≤ price b)

/-- Sort once by price. Ties retain the original input order. -/
def build (price usage : α → Nat) (xs : List α) :=
  tree usage (xs.mergeSort (before price))

theorem lookup_build (price usage : α → Nat) (xs : List α) (budget : Nat) :
    (build price usage xs).lookup budget =
      (xs.filter fun a => usage a ≤ budget).minOn? price := by
  have trans : ∀ a b c, before price a b → before price b c → before price a c := by
    simp only [before,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have total : ∀ a b, (before price a b || before price b a) = true := by
    simp [before]
    omega
  rw [build,(tree_correct usage _ budget).2]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨l,r,all,tail,prior⟩ := List.mergeSort_cons trans total a xs
    have sorted := List.pairwise_mergeSort trans total (a::xs)
    rw [all] at sorted
    have after := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    rw [all,List.find?_append,List.find?_cons]
    rw [tail,List.find?_append] at ih
    by_cases ok : usage a ≤ budget
    · simp only [List.filter_cons,decide_eq_true ok,↓reduceIte,List.minOn?_cons,← ih]
      cases h : l.find? (fun a => usage a ≤ budget) with
      | some p =>
        have hp := prior p (List.mem_of_find?_eq_some h)
        simp [before] at hp
        simp [Option.or,minOn,Nat.not_le.mpr hp]
      | none =>
        cases g : r.find? (fun a => usage a ≤ budget) with
        | none => simp [Option.or]
        | some p =>
          have hp := after p (List.mem_of_find?_eq_some g)
          simp [before] at hp
          simp [Option.or,minOn,hp]
    · simpa [ok] using ih

theorem minimum_iff (price usage : α → Nat) (xs : List α) (budget : Nat) :
    (build price usage xs).minimum.any (· ≤ budget) ↔ ∃ x ∈ xs, usage x ≤ budget := by
  rw [build,(tree_correct usage _ budget).1,(tree_correct usage _ budget).2]
  simp [List.find?_isSome]

theorem lookup_any_le (price usage : α → Nat) (xs : List α) (p u : Nat) :
    ((build price usage xs).lookup u).any (fun x => price x ≤ p) =
      xs.any (fun x => price x ≤ p && usage x ≤ u) := by
  rw [lookup_build]
  apply Bool.eq_iff_iff.mpr
  simp only [Option.any_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,h,le⟩
    obtain ⟨m,ok⟩ := List.mem_filter.mp (List.minOn?_mem h)
    exact ⟨x,m,le,of_decide_eq_true ok⟩
  · rintro ⟨x,m,le,ok⟩
    have mem := (List.mem_filter (p := fun y => decide (usage y ≤ u))).mpr ⟨m,decide_eq_true ok⟩
    exact ⟨_,(Option.some_get (List.isSome_minOn?_of_mem (f := price) mem)).symm,
      Nat.le_trans (List.apply_get_minOn?_le_of_mem mem) le⟩

/-- With strictly improving prices, the last eligible entry is optimal. -/
theorem lookup_decreasing (price usage : α → Nat) (xs : List α)
    (order : xs.Pairwise (fun a b => price b < price a)) (budget : Nat) :
    (build price usage xs).lookup budget = xs.reverse.find? (fun x => usage x ≤ budget) := by
  rw [lookup_build]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    rw [List.filter_cons,List.reverse_cons,List.find?_append,← ih tail]
    cases hit : (xs.filter fun x => usage x ≤ budget).minOn? price with
    | none =>
      by_cases ok : usage x ≤ budget <;> simp [ok,List.minOn?_cons,hit,Option.or]
    | some y =>
      have lt := head y (List.mem_filter.mp (List.minOn?_mem hit)).1
      by_cases ok : usage x ≤ budget <;>
        simp [ok,List.minOn?_cons,hit,Option.or,minOn,Nat.not_le.mpr lt]

end BudgetIndex
end Gamelib
