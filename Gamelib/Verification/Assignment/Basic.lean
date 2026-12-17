import Gamelib.Verification.Assignment.Picks
import Gamelib.Verification.Assignment.Isolation

namespace Gamelib.Assignment

variable {A X : Type}

variable (compatible : A → A → Bool)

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

private theorem filter_heads {rows : List (List A)} {xs : List A} (p : A → Bool)
    (heads : rows.mapM List.head? = some xs) (ok : ∀ x ∈ xs, p x) :
    (rows.map (List.filter p)).mapM List.head? = some xs := by
  induction rows generalizing xs with
  | nil => exact heads
  | cons row rows ih =>
    cases row with
    | nil => simp at heads
    | cons x row =>
      cases h : rows.mapM List.head? with
      | none => simp [h] at heads
      | some tail =>
        simp [h] at heads
        subst xs
        simp [ok x (by simp),ih h (fun y m => ok y (by simp [m]))]

/-- If the first choices are mutually compatible, the solver returns them
in row order, even when later choices would also work. -/
theorem solve_of_heads {rows : List (List A)} {xs : List A}
    (heads : rows.mapM List.head? = some xs)
    (ok : xs.Pairwise (fun a b => compatible a b)) :
    solve compatible rows = some xs := by
  generalize len : rows.length = n
  induction n generalizing rows xs with
  | zero =>
    simp at len
    subst rows
    simp at heads
    subst xs
    rfl
  | succ n ih =>
    cases rows with
    | nil => contradiction
    | cons row rows =>
      cases row with
      | nil => simp at heads
      | cons x row =>
        cases h : rows.mapM List.head? with
        | none => simp [h] at heads
        | some tail =>
          simp [h] at heads
          subst xs
          obtain ⟨all,rest⟩ := List.pairwise_cons.mp ok
          have hit := ih
            (filter_heads _ h all) rest (by simpa using len)
          have nonempty := valid_nonempty compatible (solve_valid compatible hit)
          simp only [solve,List.length_map] at hit
          rw [solve,List.length_cons,search,candidates]
          split <;> simp only [List.findSome?_cons,nonempty,hit] <;> rfl

theorem solve_none_iff (rows : List (List A)) :
    solve compatible rows = none ↔ ∀ xs, ¬ Valid compatible rows xs := by
  cases h : solve compatible rows with
  | some xs => exact iff_of_false (by simp) (fun no => no xs (solve_valid compatible h))
  | none =>
    have spec := search_spec compatible _ rows rfl
    unfold solve at h
    rw [h] at spec
    exact iff_of_true rfl spec

/-- A single empty row rules out every complete assignment. -/
theorem solve_of_empty_row {rows : List (List A)} (empty : [] ∈ rows) :
    solve compatible rows = none := by
  apply (solve_none_iff ..).mpr
  intro plan valid
  have hit : rows.any List.isEmpty := List.any_eq_true.mpr ⟨[],empty,rfl⟩
  rw [valid_nonempty compatible valid] at hit
  contradiction

-- Count the search depth and reject empty rows in one pass.
private def depth? (acc : Nat) : List (List A) → Option Nat
  | [] => some acc
  | [] :: _ => none
  | (_ :: _) :: rest => depth? (acc+1) rest

private theorem depth?_eq (acc : Nat) (rows : List (List A)) :
    depth? acc rows = if rows.any List.isEmpty then none else some (acc + rows.length) := by
  induction rows generalizing acc with
  | nil => simp [depth?]
  | cons row rest ih =>
    cases row with
    | nil => simp [depth?]
    | cons x xs => simp [depth?,ih,Nat.add_assoc,Nat.add_comm 1]; rfl

private def solveFast (rows : List (List A)) :=
  (depth? 0 rows).bind fun n => search compatible n rows

@[csimp] private theorem solve_fast : @solve = @solveFast := by
  funext A compatible rows
  rw [solveFast,depth?_eq,Nat.zero_add]
  split
  · rename_i h
    exact solve_of_empty_row compatible (by simpa using h)
  · rfl

variable (options : X → List A)

def Feasible (items : List X) := ∃ xs, Valid compatible (items.map options) xs

/-- A successful search witnesses feasibility for the supplied requests. -/
theorem solve_isSome_iff (items : List X) :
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
  simp [conflict,solve_isSome_iff]

/-- If a request has no choices, isolation discards all earlier requests.
A feasible suffix leaves just that request. An infeasible suffix determines
the same conflict as it would on its own. -/
theorem conflict_of_empty_row (before after : List X) (x : X) (empty : options x = []) :
    conflict compatible options (before ++ x :: after) =
      some ((conflict compatible options after).getD [x]) := by
  have forced (xs : List X) (mem : x ∈ xs) :
      (solve compatible (xs.map options)).isSome = false := by
    rw [solve_of_empty_row compatible (List.mem_map.mpr ⟨x,mem,empty⟩)]
    rfl
  unfold conflict
  rw [forced _ (by simp),isolate_of_forced_failure _ before after x forced]
  simp only [Bool.false_eq_true,ite_false]
  split <;> rfl

theorem conflict_minimal {items core : List X} (h : conflict compatible options items = some core) :
    core.Sublist items ∧ ¬ Feasible compatible options core ∧
    ∀ ys, ys.Sublist core → ys.length < core.length → Feasible compatible options ys := by
  unfold conflict at h
  split at h
  · contradiction
  · rename_i no
    cases h
    refine isolate_spec _ _ (solve_isSome_iff compatible options) ?_ items
      (fun ok => no ((solve_isSome_iff ..).mpr ok))
    rintro xs ys sub ⟨zs,ok⟩
    obtain ⟨ws,_,valid⟩ := valid_sublist compatible ok (sub.map options)
    exact ⟨ws,valid⟩

/-- Keep the first solution or isolate an inclusion-minimal conflict.
The initial feasibility check supplies the witness on success. -/
def solveOrConflict (items : List X) : Except (List X) (List A) :=
  match solve compatible (items.map options) with
  | some xs => .ok xs
  | none => .error (isolate (fun xs => (solve compatible (xs.map options)).isSome) items)

/-- The combined search makes the same choice as each separate query. -/
theorem solveOrConflict_result (items : List X) :
    match solveOrConflict compatible options items with
    | .ok xs => solve compatible (items.map options) = some xs ∧
        conflict compatible options items = none
    | .error core => solve compatible (items.map options) = none ∧
        conflict compatible options items = some core := by
  unfold solveOrConflict
  cases hit : solve compatible (items.map options) <;> simp [conflict,hit]

/-- Prove a claim about the combined search using the separate query results
in each branch. The plan and conflict retain their original order. -/
@[elab_as_elim] theorem solveOrConflict_elim (items : List X) {motive : Except (List X) (List A) → Prop}
    (ok : ∀ xs, solve compatible (items.map options) = some xs →
      conflict compatible options items = none → motive (.ok xs))
    (error : ∀ core, solve compatible (items.map options) = none →
      conflict compatible options items = some core → motive (.error core)) :
    motive (solveOrConflict compatible options items) := by
  have result := solveOrConflict_result compatible options items
  cases h : solveOrConflict compatible options items <;> rw [h] at result
  · exact error _ result.1 result.2
  · exact ok _ result.1 result.2

theorem solveOrConflict_spec (items : List X) :
    match solveOrConflict compatible options items with
    | .ok xs => Valid compatible (items.map options) xs
    | .error core => core.Sublist items ∧ ¬ Feasible compatible options core ∧
        ∀ ys, ys.Sublist core → ys.length < core.length → Feasible compatible options ys := by
  refine solveOrConflict_elim compatible options items ?_ ?_
  · exact fun _ hit _ => solve_valid compatible hit
  · exact fun _ _ hit => conflict_minimal compatible options hit

namespace Internal

-- Retain a pointer to the suffix after the last empty row, without reversing
-- the requests or comparing request identities.
private def lastEmpty (found : Option (X × List (X × List A))) :
    List (X × List A) → Option (X × List (X × List A))
  | [] => found
  | (x,row) :: rest =>
    lastEmpty (if row.isEmpty then some (x,rest) else found) rest

private theorem lastEmpty_spec (found : Option (X × List (X × List A)))
    (qs : List (X × List A)) {x : X} {tail : List (X × List A)}
    (h : lastEmpty found qs = some (x,tail)) :
    found = some (x,tail) ∨ ∃ pre, qs = pre ++ (x,[]) :: tail := by
  induction qs generalizing found with
  | nil => exact .inl h
  | cons q qs ih =>
    obtain ⟨item,row⟩ := q
    rw [lastEmpty] at h
    rcases ih _ h with prev | ⟨pre,rfl⟩
    · split at prev
      · rename_i empty
        cases prev
        exact .inr ⟨[],by simp [List.isEmpty_iff.mp empty]⟩
      · exact .inl prev
    · exact .inr ⟨(item,row) :: pre,rfl⟩

private def isolateRows (run : List (List A) → Option (List A))
    (qs : List (X × List A)) : List X :=
  let passes := fun xs : List (X × List A) => (run (xs.map Prod.snd)).isSome
  match lastEmpty none qs with
  | none => (isolate passes qs).map Prod.fst
  | some (x,tail) =>
    if passes tail then [x] else (isolate passes tail).map Prod.fst

private theorem isolateRows_eq (run : List (List A) → Option (List A))
    (same : ∀ rows, run rows = solve compatible rows) (qs : List (X × List A)) :
    isolateRows run qs =
      (isolate (fun xs => (run (xs.map Prod.snd)).isSome) qs).map Prod.fst := by
  unfold isolateRows
  cases h : lastEmpty none qs with
  | none => rfl
  | some p =>
    obtain ⟨x,tail⟩ := p
    obtain ⟨pre,rfl⟩ := (lastEmpty_spec none qs h).resolve_left (by simp)
    have forced (xs : List (X × List A)) (mem : (x,[]) ∈ xs) :
        (run (xs.map Prod.snd)).isSome = false := by
      rw [same,solve_of_empty_row compatible (List.mem_map.mpr ⟨_,mem,rfl⟩)]
      rfl
    rw [isolate_of_forced_failure _ pre tail (x,[]) forced]
    dsimp only
    split <;> rfl

-- Keep each original item alongside its prepared row. Trials reuse the row
-- and the result retains the original items even when their options coincide.
def preparedSearchWith (run : List (List A) → Option (List A)) (items : List X) :
    Except (List X) (List A) :=
  let rows := items.map options
  match run rows with
  | some xs => .ok xs
  | none => .error (isolateRows run (items.zipWith Prod.mk rows))

theorem preparedSearchWith_eq (run : List (List A) → Option (List A))
    (same : ∀ rows, run rows = solve compatible rows) (items : List X) :
    preparedSearchWith options run items = solveOrConflict compatible options items := by
  have paired : items.zipWith Prod.mk (items.map options) = items.map fun x => (x,options x) := by
    simpa [List.zip] using (List.zip_map' (f := id) (g := options) (l := items))
  simp [preparedSearchWith,isolateRows_eq compatible run same,same,solveOrConflict,
    paired,isolate_map,Function.comp_def]

end Internal

private def preparedSearch (items : List X) :=
  Internal.preparedSearchWith options (solve compatible) items

@[csimp] private theorem solveOrConflict_fast : @solveOrConflict = @preparedSearch := by
  funext A X compatible options items
  exact (Internal.preparedSearchWith_eq compatible options _ (fun _ => rfl) items).symm

private def preparedConflict (items : List X) : Option (List X) :=
  match preparedSearch compatible options items with
  | .ok _ => none
  | .error core => some core

@[csimp] private theorem conflict_fast : @conflict = @preparedConflict := by
  funext A X compatible options items
  unfold preparedConflict
  rw [← solveOrConflict_fast]
  refine solveOrConflict_elim compatible options items ?_ ?_ <;> exact fun _ _ hit => hit

end Gamelib.Assignment
