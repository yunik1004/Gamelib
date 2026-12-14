import Gamelib.Core.Foundation

namespace Gamelib.Assignment

variable {A X : Type}

/-- Choose exactly one element from each row, preserving occurrence order. -/
def Picks : List (List A) → List A → Prop
  | [], [] => True
  | row :: rest, x :: xs => x ∈ row ∧ Picks rest xs
  | _, _ => False

variable (compatible : A → A → Bool)

def Valid (rows : List (List A)) (xs : List A) :=
  Picks rows xs ∧ xs.Pairwise (fun x y => compatible x y)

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

-- If the first candidate allows every remaining option, changing it cannot
-- repair an impossible suffix.
private def candidates (row : List A) (rest : List (List A)) :=
  match row with
  | [] => []
  | x :: _ => if rest.all (fun r => r.all (compatible x)) then [x] else row

private theorem candidate_mem {row : List A} {rest : List (List A)} {x : A}
    (mem : x ∈ candidates compatible row rest) : x ∈ row := by
  cases row with
  | nil => contradiction
  | cons a row => rw [candidates] at mem; split at mem <;> simp_all

private theorem candidate_exists {row : List A} {rest : List (List A)} {x : A} {xs : List A}
    (h : Valid compatible (row :: rest) (x :: xs)) :
    ∃ y ∈ candidates compatible row rest,
      Valid compatible (rest.map (List.filter (compatible y))) xs := by
  cases row with
  | nil => simp [Valid,Picks] at h
  | cons a row =>
    rw [candidates]
    split
    · rename_i all
      have same : rest.map (List.filter (compatible a)) = rest := by
        conv => rhs; rw [← List.map_id rest]
        apply List.map_congr_left
        intro r m
        exact List.filter_eq_self.mpr (List.all_eq_true.mp (List.all_eq_true.mp all r m))
      refine ⟨a,by simp,?_⟩
      rw [same]
      exact ⟨h.1.2,(List.pairwise_cons.mp h.2).2⟩
    · exact ⟨x,(valid_cons ..).mp h⟩

private def search : Nat → List (List A) → Option (List A)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel+1, row :: rest =>
    (candidates compatible row rest).findSome? fun x =>
      let next := rest.map (List.filter (compatible x))
      if next.any List.isEmpty then none
      else (search fuel next).map (x :: ·)

/-- Try candidates in row order. Reject a partial assignment as soon as it
leaves a later row without candidates. -/
def solve (rows : List (List A)) := search compatible rows.length rows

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

private theorem search_spec (fuel : Nat) (rows : List (List A)) (len : rows.length = fuel) :
    match search compatible fuel rows with
    | some xs => Valid compatible rows xs
    | none => ∀ xs, ¬ Valid compatible rows xs := by
  induction fuel generalizing rows with
  | zero => simp at len; subst rows; simp [search,Valid,Picks]
  | succ fuel ih =>
    cases rows with
    | nil => simp at len
    | cons row rest =>
      simp at len
      rw [search]
      split
      · rename_i hit
        obtain ⟨x,mem,eq⟩ := List.exists_of_findSome?_eq_some hit
        dsimp only at eq
        split at eq
        · contradiction
        · obtain ⟨xs,found,rfl⟩ := Option.map_eq_some_iff.mp eq
          have ok := ih _ (by simp [len] :
            (rest.map (List.filter (compatible x))).length = fuel)
          rw [found] at ok
          exact (valid_cons ..).mpr ⟨candidate_mem compatible mem,ok⟩
      · rename_i miss
        intro xs ok
        cases xs with
        | nil => exact ok.1
        | cons x xs =>
          obtain ⟨x,mem,tail⟩ := candidate_exists compatible ok
          have no := List.findSome?_eq_none_iff.mp miss x mem
          simp [valid_nonempty compatible tail] at no
          have bad := ih _ (by simp [len] :
            (rest.map (List.filter (compatible x))).length = fuel)
          rw [no] at bad
          exact bad xs tail

theorem solve_valid {rows : List (List A)} {xs : List A}
    (h : solve compatible rows = some xs) : Valid compatible rows xs := by
  have spec := search_spec compatible _ rows rfl
  unfold solve at h
  rw [h] at spec
  exact spec

theorem solve_none_iff (rows : List (List A)) :
    solve compatible rows = none ↔ ∀ xs, ¬ Valid compatible rows xs := by
  cases h : solve compatible rows with
  | some xs => exact iff_of_false (by simp) (fun no => no xs (solve_valid compatible h))
  | none =>
    have spec := search_spec compatible _ rows rfl
    unfold solve at h
    rw [h] at spec
    exact iff_of_true rfl spec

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

variable (options : X → List A)

def Feasible (items : List X) := ∃ xs, Valid compatible (items.map options) xs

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

theorem isolate_spec (test : List X → Bool) (P : List X → Prop)
    (check : ∀ xs, test xs ↔ P xs)
    (down : ∀ {xs ys}, ys.Sublist xs → P xs → P ys) (items : List X) (bad : ¬ P items) :
    let core := isolate test items
    core.Sublist items ∧ ¬ P core ∧
      ∀ ys, ys.Sublist core → ys.length < core.length → P ys := by
  simpa only [isolate,List.nil_append] using shrink_spec test P check down [] items bad

private theorem possible (items : List X) :
    (solve compatible (items.map options)).isSome ↔ Feasible compatible options items := by
  cases eq : solve compatible (items.map options) with
  | none =>
    have no := (solve_none_iff compatible _).mp eq
    simp [Feasible,no]
  | some xs => exact iff_of_true rfl ⟨xs,solve_valid compatible eq⟩

/-- A failing sublist whose every proper sublist is feasible. Different input
orders may isolate different conflicts. -/
def conflict (items : List X) : Option (List X) :=
  if (solve compatible (items.map options)).isSome then none
  else some (isolate (fun xs => (solve compatible (xs.map options)).isSome) items)

theorem conflict_none_iff (items : List X) :
    conflict compatible options items = none ↔ Feasible compatible options items := by
  simp [conflict,possible]

theorem conflict_minimal {items core : List X} (h : conflict compatible options items = some core) :
    core.Sublist items ∧ ¬ Feasible compatible options core ∧
    ∀ ys, ys.Sublist core → ys.length < core.length → Feasible compatible options ys := by
  unfold conflict at h
  split at h
  · contradiction
  · rename_i no
    cases h
    refine isolate_spec _ _ (possible compatible options) ?_ items
      (fun ok => no ((possible ..).mpr ok))
    rintro xs ys sub ⟨zs,ok⟩
    obtain ⟨ws,_,valid⟩ := valid_sublist compatible ok (sub.map options)
    exact ⟨ws,valid⟩

/-- Keep the first solution or isolate an inclusion-minimal conflict.
The initial feasibility check supplies the witness on success. -/
def solveOrConflict (items : List X) : Except (List X) (List A) :=
  match solve compatible (items.map options) with
  | some xs => .ok xs
  | none => .error (isolate (fun xs => (solve compatible (xs.map options)).isSome) items)

theorem solveOrConflict_spec (items : List X) :
    match solveOrConflict compatible options items with
    | .ok xs => Valid compatible (items.map options) xs
    | .error core => core.Sublist items ∧ ¬ Feasible compatible options core ∧
        ∀ ys, ys.Sublist core → ys.length < core.length → Feasible compatible options ys := by
  unfold solveOrConflict
  cases hit : solve compatible (items.map options) with
  | some xs => exact solve_valid compatible hit
  | none =>
    apply conflict_minimal compatible options
    simp [conflict,hit]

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
