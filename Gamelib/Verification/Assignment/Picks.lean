namespace Gamelib.Assignment

variable {A : Type}

/-- Choose exactly one element from each row, preserving occurrence order. -/
def Picks : List (List A) → List A → Prop
  | [], [] => True
  | row :: rest, x :: xs => x ∈ row ∧ Picks rest xs
  | _, _ => False

instance instDecidablePicks [DecidableEq A] : (rows : List (List A)) → (xs : List A) →
    Decidable (Picks rows xs)
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id
  | row :: rest, x :: xs =>
    letI := instDecidablePicks rest xs
    inferInstanceAs (Decidable (x ∈ row ∧ Picks rest xs))

variable (compatible : A → A → Bool)

def Valid (rows : List (List A)) (xs : List A) :=
  Picks rows xs ∧ xs.Pairwise (fun x y => compatible x y)

instance instDecidableValid [DecidableEq A] (rows : List (List A)) (xs : List A) :
    Decidable (Valid compatible rows xs) := by
  unfold Valid
  infer_instance

theorem picks_filter (p : A → Bool) (rows : List (List A)) (xs : List A) :
    Picks (rows.map (List.filter p)) xs ↔ Picks rows xs ∧ ∀ x ∈ xs, p x := by
  induction rows generalizing xs with
  | nil => cases xs <;> simp [Picks]
  | cons row rest ih =>
    cases xs <;> simp [Picks,ih]
    grind

theorem valid_cons (row : List A) (rest : List (List A)) (x : A) (xs : List A) :
    Valid compatible (row :: rest) (x :: xs) ↔
      x ∈ row ∧ Valid compatible (rest.map (List.filter (compatible x))) xs := by
  simp only [Valid,Picks,picks_filter,List.pairwise_cons]
  grind

/-- A valid assignment leaves no row empty. -/
theorem valid_nonempty {rows : List (List A)} {xs : List A}
    (h : Valid compatible rows xs) : rows.any List.isEmpty = false := by
  have picks := h.1
  clear h
  induction rows generalizing xs with
  | nil => rfl
  | cons row rest ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨mem,tail⟩ := picks
      simp [ih tail,List.ne_nil_of_mem mem]

theorem valid_sublist {rows small : List (List A)} {xs : List A}
    (h : Valid compatible rows xs) (sub : small.Sublist rows) :
    ∃ ys, ys.Sublist xs ∧ Valid compatible small ys := by
  induction sub generalizing xs with
  | slnil => exact ⟨xs,.refl _,h⟩
  | cons row _ ih =>
    cases xs with
    | nil => exact False.elim h.1
    | cons x xs =>
      obtain ⟨ys,s,ok⟩ := ih ⟨h.1.2,(List.pairwise_cons.mp h.2).2⟩
      exact ⟨ys,s.cons x,ok⟩
  | cons_cons row _ ih =>
    cases xs with
    | nil => exact False.elim h.1
    | cons x xs =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp h.2
      obtain ⟨ys,s,ok⟩ := ih ⟨h.1.2,tail⟩
      exact ⟨x::ys,s.cons_cons x,⟨h.1.1,ok.1⟩,
        List.pairwise_cons.mpr ⟨fun y mem => first y (s.subset mem),ok.2⟩⟩

theorem Picks.length_eq {rows : List (List A)} {xs : List A} (h : Picks rows xs) :
    xs.length = rows.length := by
  induction rows generalizing xs with
  | nil => cases xs <;> simp_all [Picks]
  | cons row rest ih =>
    cases xs <;> simp [Picks] at h ⊢
    exact ih h.2

theorem Picks.at_index {rows : List (List A)} {xs : List A} (h : Picks rows xs)
    {i : Nat} {x : A} (atRow : xs[i]? = some x) : ∃ row, rows[i]? = some row ∧ x ∈ row := by
  induction rows generalizing xs i with
  | nil => cases xs <;> simp_all [Picks]
  | cons row rest ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      cases i with
      | zero => simp at atRow; subst x; exact ⟨row,rfl,h.1⟩
      | succ i => exact ih h.2 (by simpa using atRow : xs[i]? = some x)

end Gamelib.Assignment
