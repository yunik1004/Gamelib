namespace Gamelib.Assignment

variable {X : Type}

private def shrink (test : List X → Bool) (keep : List X) : List X → List X
  | [] => []
  | x :: rest =>
    if test (keep ++ rest) then
      x :: shrink test (keep ++ [x]) rest
    else shrink test keep rest

private theorem shrink_spec (test : List X → Bool) (P : List X → Prop)
    (check : ∀ xs, test xs ↔ P xs)
    (down : ∀ {xs ys}, ys.Sublist xs → P xs → P ys) (keep items : List X)
    (bad : ¬ P (keep ++ items)) :
    let core := shrink test keep items
    core.Sublist items ∧ ¬ P (keep ++ core) ∧
    ∀ ys, ys.Sublist core → ys.length < core.length → P (keep ++ ys) := by
  induction items generalizing keep with
  | nil => simp [shrink] at *; exact bad
  | cons x rest ih =>
    rw [shrink]
    split
    · rename_i yes
      have feasible := (check _).mp yes
      obtain ⟨sub,still,smaller⟩ := ih (keep ++ [x]) (by simpa using bad)
      simp only [List.append_assoc,List.singleton_append] at still smaller
      refine ⟨sub.cons_cons x,still,?_⟩
      intro ys m lt
      rcases List.sublist_cons_iff.mp m with skipped | ⟨tail,rfl,taken⟩
      · exact down ((skipped.trans sub).append_left keep) feasible
      · exact smaller tail taken (by simpa using lt)
    · rename_i no
      obtain ⟨sub,proof⟩ := ih keep (fun ok => no ((check _).mpr ok))
      exact ⟨sub.cons x,proof⟩

/-- Remove dispensable requests from a failed check. The caller establishes that
passing the check is preserved by removing requests. -/
def isolate (test : List X → Bool) (items : List X) : List X :=
  shrink test [] items

private theorem shrink_cons (test : List X → Bool) (x : X) (keep xs : List X) :
    shrink test (x :: keep) xs = shrink (fun ys => test (x :: ys)) keep xs := by
  induction xs generalizing keep with
  | nil => rfl
  | cons y ys ih => simp only [shrink,List.cons_append,ih]

/-- Retain the first row if removing it makes the remaining rows pass.
In that case include it in all subsequent tests. -/
theorem isolate_cons (test : List X → Bool) (x : X) (xs : List X) :
    isolate test (x :: xs) =
      if test xs then x :: isolate (fun ys => test (x :: ys)) xs else isolate test xs := by
  unfold isolate
  rw [shrink,List.nil_append,List.nil_append,shrink_cons]

/-- When every list containing `x` fails, isolation drops the entire prefix.
It keeps just `x` if the suffix passes and otherwise isolates the suffix. -/
theorem isolate_of_forced_failure (test : List X → Bool) (before after : List X) (x : X)
    (forced : ∀ xs, x ∈ xs → test xs = false) :
    isolate test (before ++ x :: after) =
      if test after then [x] else isolate test after := by
  have discard (ys : List X) : shrink test [x] ys = [] := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [shrink,forced _ (by simp)]
      exact ih
  induction before with
  | nil =>
    simp only [isolate,List.nil_append,shrink]
    split <;> simp [discard]
  | cons a before ih =>
    unfold isolate at *
    rw [List.cons_append,shrink,List.nil_append,forced _ (by simp)]
    exact ih

private theorem shrink_map {Y : Type} (f : X → Y) (test : List Y → Bool)
    (keep items : List X) :
    shrink test (keep.map f) (items.map f) =
      (shrink (fun xs => test (xs.map f)) keep items).map f := by
  induction items generalizing keep with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,shrink,List.map_append]
    split
    · simpa using congrArg (List.cons (f x)) (ih (keep ++ [x]))
    · exact ih keep

/-- Preparing each request before isolation retains exactly the same occurrences
as preparing each trial sublist, even when distinct requests map to equal values. -/
theorem isolate_map {Y : Type} (f : X → Y) (test : List Y → Bool) (items : List X) :
    isolate test (items.map f) =
      (isolate (fun xs => test (xs.map f)) items).map f :=
  shrink_map f test [] items

theorem isolate_spec (test : List X → Bool) (P : List X → Prop)
    (check : ∀ xs, test xs ↔ P xs)
    (down : ∀ {xs ys}, ys.Sublist xs → P xs → P ys) (items : List X) (bad : ¬ P items) :
    let core := isolate test items
    core.Sublist items ∧ ¬ P core ∧
      ∀ ys, ys.Sublist core → ys.length < core.length → P ys := by
  simpa only [isolate,List.nil_append] using shrink_spec test P check down [] items bad

end Gamelib.Assignment
