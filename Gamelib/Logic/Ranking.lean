/-! Rank candidates by ordered keys and select the first preferred item. -/

namespace Gamelib

/-- Compare keys in declaration order, stopping at the first difference. -/
def byKeys {T : Type} (keys : List (T → T → Ordering)) (a b : T) : Ordering :=
  match keys with
  | [] => .eq
  | k :: rest => match k a b with
    | .eq => byKeys rest a b
    | ord => ord

/-- Compare the values returned by `read` in ascending order. -/
def ascending {T Key : Type} [Ord Key] (read : T → Key) (a b : T) :=
  compare (read a) (read b)

/-- A non-strict comparator suitable for stable sorting with List.mergeSort. -/
def preferBy {T : Type} (keys : List (T → T → Ordering)) (a b : T) : Bool :=
  byKeys keys a b != .gt

/-- Keep the preferred item in one left-to-right pass. Use a non-strict comparator
to retain the first item on ties. An empty list returns `none`. -/
def bestBy? {A : Type} (le : A → A → Bool) (xs : List A) : Option A :=
  xs.foldl (fun current x => some (current.elim x (fun y => if le y x then y else x))) none

/-- With a total, transitive comparison, the scan selects exactly the first
element of the stable sort, even if several elements have equal keys. -/
theorem bestBy?_eq_head?_mergeSort {A : Type} {le : A → A → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, (le a b || le b a) = true) (xs : List A) :
    bestBy? le xs = (xs.mergeSort le).head? := by
  let choose := fun a b : A => if le a b then a else b
  let pick := fun (acc : Option A) x => some (acc.elim x (fun y => choose y x))
  have assoc (a b c : A) : choose (choose a b) c = choose a (choose b c) := by
    unfold choose
    have ab := total a b
    have bc := total b c
    simp only [Bool.or_eq_true] at ab bc
    grind
  have head (x : A) (ys : List A) :
      ((x :: ys).mergeSort le).head? =
        some ((ys.mergeSort le).head?.elim x (choose x)) := by
    obtain ⟨l, r, all, tail, prior⟩ := List.mergeSort_cons trans total x ys
    have sorted := List.pairwise_mergeSort trans total (x :: ys)
    rw [all] at sorted ⊢
    rw [tail]
    cases l with
    | cons a as' =>
      have h := prior a (by simp)
      simp [Option.elim, choose, show le x a = false by simpa using h]
    | nil =>
      cases r with
      | nil => rfl
      | cons a as' =>
        have h : le x a := (List.pairwise_cons.mp sorted).1 a (by simp)
        simp [Option.elim, choose, h]
  have scan (ys : List A) (x : A) :
      ys.foldl pick (some x) = ((x :: ys).mergeSort le).head? := by
    induction ys generalizing x with
    | nil => simp
    | cons y ys ih =>
      change ys.foldl pick (some (choose x y)) = _
      rw [ih, head, head x, head y]
      cases (ys.mergeSort le).head? <;> simp [Option.elim, assoc]
  cases xs with
  | nil => simp [bestBy?]
  | cons x xs => exact scan xs x

/-- The selected item belongs to the input and ranks at least as high as every candidate. -/
theorem bestBy?_spec {A : Type} {le : A → A → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, (le a b || le b a) = true) {xs : List A} {x : A}
    (found : bestBy? le xs = some x) :
    x ∈ xs ∧ ∀ y ∈ xs, le x y := by
  rw [bestBy?_eq_head?_mergeSort trans total] at found
  obtain ⟨ys, head⟩ := List.head?_eq_some_iff.mp found
  have sorted := List.pairwise_mergeSort trans total xs
  rw [head] at sorted
  have mem (y : A) : y ∈ xs ↔ y = x ∨ y ∈ ys := by
    rw [← List.mem_mergeSort (le := le), head, List.mem_cons]
  refine ⟨(mem x).mpr (.inl rfl), fun y hy => ?_⟩
  rcases (mem y).mp hy with rfl | tail
  · simpa using total y y
  · exact (List.pairwise_cons.mp sorted).1 y tail

end Gamelib
