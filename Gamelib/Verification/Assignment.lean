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

private theorem valid_nonempty {rows : List (List A)} {xs : List A}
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

private theorem picks_modify (p : A → Bool) (rows : List (List A)) (xs : List A)
    (i : Nat) (lt : i < rows.length) :
    Picks (rows.modify i (List.filter p)) xs ↔
      Picks rows xs ∧ ∃ x, xs[i]? = some x ∧ p x := by
  induction rows generalizing xs i with
  | nil => simp at lt
  | cons row rest ih =>
    cases xs with
    | nil => simp [List.modify_cons,Picks]; split <;> simp [Picks]
    | cons a xs =>
      cases i with
      | zero => simp [List.modify_cons,Picks]; grind
      | succ i =>
        simp at lt
        simp [Picks,ih xs i lt,and_assoc]

/-- Find a complete assignment whose choice at zero-based row i passes p.
An out-of-range row has no witness. -/
def solveAt (rows : List (List A)) (i : Nat) (p : A → Bool) :=
  if i < rows.length then solve compatible (rows.modify i (List.filter p)) else none

theorem solveAt_valid {rows : List (List A)} {i : Nat} {p : A → Bool} {xs : List A}
    (h : solveAt compatible rows i p = some xs) :
    Valid compatible rows xs ∧ ∃ x, xs[i]? = some x ∧ p x := by
  unfold solveAt at h
  split at h
  · rename_i lt
    obtain ⟨picks,ok⟩ := solve_valid compatible h
    obtain ⟨base,hit⟩ := (picks_modify p rows xs i lt).mp picks
    exact ⟨⟨base,ok⟩,hit⟩
  · contradiction

theorem solveAt_iff (rows : List (List A)) (i : Nat) (p : A → Bool) :
    (solveAt compatible rows i p).isSome ↔
      ∃ xs, Valid compatible rows xs ∧ ∃ x, xs[i]? = some x ∧ p x := by
  constructor
  · intro someResult
    obtain ⟨xs,hit⟩ := Option.isSome_iff_exists.mp someResult
    exact ⟨xs,solveAt_valid compatible hit⟩
  · rintro ⟨xs,valid,x,atRow,yes⟩
    have lt : i < rows.length := by
      rw [← valid.1.length_eq]
      exact (List.getElem?_eq_some_iff.mp atRow).choose
    rw [solveAt,ite_eq_left lt]
    cases eq : solve compatible (rows.modify i (List.filter p)) with
    | some => rfl
    | none =>
      exact ((solve_none_iff compatible _).mp eq xs
        ⟨(picks_modify p rows xs i lt).mpr ⟨valid.1,x,atRow,yes⟩,valid.2⟩).elim

variable {K : Type} [DecidableEq K] (key : A → K)

/-- Distinct keys that occur at row i in at least one complete solution. -/
def support (rows : List (List A)) (i : Nat) : List K :=
  (((rows[i]?.getD []).map key).eraseDups).filter fun k =>
    (solveAt compatible rows i (fun x => key x == k)).isSome

theorem mem_support (rows : List (List A)) (i : Nat) (k : K) :
    k ∈ support compatible key rows i ↔
      ∃ xs, Valid compatible rows xs ∧ (xs.map key)[i]? = some k := by
  simp only [support,List.mem_filter,List.mem_eraseDups,List.mem_map,solveAt_iff,
    List.getElem?_map,Option.map_eq_some_iff,beq_iff_eq]
  constructor
  · exact And.right
  · rintro h
    refine ⟨?_,h⟩
    obtain ⟨xs,ok,x,atRow,eq⟩ := h
    obtain ⟨row,found,mem⟩ := ok.1.at_index atRow
    exact ⟨x,by simpa [found] using mem,eq⟩

inductive Multiplicity (A : Type) where
  | impossible
  | unique (solution : List A)
  | multiple (first second : List A)
  deriving Repr, DecidableEq

/-- Compare solutions by key at each occurrence. Return two witnesses when
the choice of keys is ambiguous. -/
def classifyBy (rows : List (List A)) : Multiplicity A :=
  match solve compatible rows with
  | none => .impossible
  | some xs =>
    match xs.zipIdx.findSome? (fun (x,i) => solveAt compatible rows i (fun y => key y != key x)) with
    | none => .unique xs
    | some ys => .multiple xs ys

def Multiplicity.Spec (valid : List A → Prop) : Multiplicity A → Prop
  | .impossible => ∀ xs, ¬ valid xs
  | .unique xs => valid xs ∧
      ∀ ys, valid ys → ys.map key = xs.map key
  | .multiple xs ys => valid xs ∧ valid ys ∧
      ys.map key ≠ xs.map key

theorem classifyBy_sound (rows : List (List A)) :
    Multiplicity.Spec key (Valid compatible rows) (classifyBy compatible key rows) := by
  unfold classifyBy
  cases eq : solve compatible rows with
  | none => exact (solve_none_iff compatible rows).mp eq
  | some xs =>
    have valid := solve_valid compatible eq
    dsimp only
    split
    · rename_i none
      refine ⟨valid,?_⟩
      intro ys ok
      apply List.ext_getElem
      · simp [valid.1.length_eq,ok.1.length_eq]
      intro i hi hj
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map]
      have miss := List.findSome?_eq_none_iff.mp none (xs[i],i)
        (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj))
      apply Classical.byContradiction
      intro diff
      have hit := (solveAt_iff compatible rows i (fun y => key y != key xs[i])).mpr
        ⟨ys,ok,ys[i],List.getElem?_eq_getElem hi,by simp [diff]⟩
      rw [miss] at hit
      contradiction
    · rename_i found
      obtain ⟨⟨x,i⟩,mem,hit⟩ := List.exists_of_findSome?_eq_some found
      obtain ⟨ok,y,atY,ne⟩ := solveAt_valid compatible hit
      have atX : xs[i]? = some x := List.mem_zipIdx_iff_getElem?.mp mem
      refine ⟨valid,ok,?_⟩
      intro same
      have := congrArg (fun zs => zs[i]?) same
      simp [atX,atY] at this
      simp [this] at ne

/-- A named request can constrain one row without changing the original domains. -/
structure Restriction (A : Type) where
  row : Nat
  accepts : A → Bool

def Restriction.pin (key : A → K) (row : Nat) (k : K) : Restriction A :=
  ⟨row,fun x => key x == k⟩

def Restriction.Holds (r : Restriction A) (xs : List A) :=
  ∃ x, xs[r.row]? = some x ∧ r.accepts x

variable {R : Type} (rule : R → Restriction A)

def ValidWith (rows : List (List A)) (requests : List R) (xs : List A) :=
  Valid compatible rows xs ∧ ∀ r ∈ requests, (rule r).Holds xs

/-- Apply all requests, including multiple conditions on the same occurrence. -/
def solveWith (rows : List (List A)) : List R → Option (List A)
  | [] => solve compatible rows
  | r :: rest =>
    let req := rule r
    if req.row < rows.length then
      solveWith (rows.modify req.row (List.filter req.accepts)) rest
    else none

theorem validWith_cons (rows : List (List A)) (r : R) (rest : List R) (xs : List A)
    (lt : (rule r).row < rows.length) :
    ValidWith compatible rule rows (r :: rest) xs ↔
    ValidWith compatible rule (rows.modify (rule r).row (List.filter (rule r).accepts)) rest xs := by
  simp only [ValidWith,Valid,List.forall_mem_cons,picks_modify _ _ _ _ lt,Restriction.Holds]
  grind

theorem solveWith_valid {rows : List (List A)} {requests : List R} {xs : List A}
    (h : solveWith compatible rule rows requests = some xs) :
    ValidWith compatible rule rows requests xs := by
  induction requests generalizing rows with
  | nil => exact ⟨solve_valid compatible h,by simp⟩
  | cons r rest ih =>
    rw [solveWith] at h
    split at h
    · rename_i lt
      exact (validWith_cons compatible rule rows r rest xs lt).mpr (ih h)
    · contradiction

theorem solveWith_iff (rows : List (List A)) (requests : List R) :
    (solveWith compatible rule rows requests).isSome ↔
      ∃ xs, ValidWith compatible rule rows requests xs := by
  constructor
  · intro h
    obtain ⟨xs,eq⟩ := Option.isSome_iff_exists.mp h
    exact ⟨xs,solveWith_valid compatible rule eq⟩
  · rintro ⟨xs,h⟩
    induction requests generalizing rows with
    | nil =>
      rw [solveWith]
      cases eq : solve compatible rows with
      | some => rfl
      | none => exact ((solve_none_iff compatible _).mp eq xs h.1).elim
    | cons r rest ih =>
      obtain ⟨x,hit,_⟩ := h.2 r (by simp)
      have lt : (rule r).row < rows.length := by
        rw [← h.1.1.length_eq]
        exact (List.getElem?_eq_some_iff.mp hit).choose
      simp only [solveWith,lt,ite_true]
      exact ih _ ((validWith_cons compatible rule rows r rest xs lt).mp h)

inductive Diagnosis (A R : Type) where
  | assigned (xs : List A)
  | invalidRow (request : R)
  | impossible
  | conflict (core : List R)
  deriving DecidableEq, Repr

/-- Keep all original rows when isolating conflicting requests. Invalid
indices take precedence over checking the base assignment. -/
def diagnose (rows : List (List A)) (requests : List R) : Diagnosis A R :=
  match requests.find? (fun r => rows.length ≤ (rule r).row) with
  | some r => .invalidRow r
  | none =>
    match solveWith compatible rule rows requests with
    | some xs => .assigned xs
    | none =>
      let core := isolate (fun rs => (solveWith compatible rule rows rs).isSome) requests
      if core.isEmpty then .impossible else .conflict core

def DiagnosisSpec (rows : List (List A)) (requests : List R) : Diagnosis A R → Prop
  | .invalidRow r => r ∈ requests ∧ rows.length ≤ (rule r).row
  | .assigned xs => ValidWith compatible rule rows requests xs
  | .impossible => ∀ xs, ¬ Valid compatible rows xs
  | .conflict core =>
    core.Sublist requests ∧ core ≠ [] ∧
    (∀ xs, ¬ ValidWith compatible rule rows core xs) ∧
    ∀ rs, rs.Sublist core → rs.length < core.length → ∃ xs, ValidWith compatible rule rows rs xs

theorem diagnose_sound (rows : List (List A)) (requests : List R) :
    DiagnosisSpec compatible rule rows requests (diagnose compatible rule rows requests) := by
  unfold diagnose
  split
  · rename_i hit
    have bad := List.find?_some hit
    exact ⟨List.mem_of_find?_eq_some hit,of_decide_eq_true bad⟩
  · split
    · rename_i ok
      exact solveWith_valid compatible rule ok
    · rename_i fail
      have down {xs ys : List R} (s : ys.Sublist xs)
          (h : ∃ sol, ValidWith compatible rule rows xs sol) :
          ∃ sol, ValidWith compatible rule rows ys sol := by
        obtain ⟨sol,ok,all⟩ := h
        exact ⟨sol,ok,fun r m => all r (s.subset m)⟩
      have bad : ¬ ∃ sol, ValidWith compatible rule rows requests sol := by
        rw [← solveWith_iff,fail]
        simp
      have spec := isolate_spec _ _ (solveWith_iff compatible rule rows) down requests bad
      dsimp only at spec ⊢
      generalize eq : isolate _ requests = core at spec ⊢
      obtain ⟨sub,still,minimal⟩ := spec
      split
      · rename_i empty
        have nil : core = [] := by simpa using empty
        rw [nil] at still
        exact fun xs h => still ⟨xs,h,by simp⟩
      · rename_i some
        exact ⟨sub,by simpa using some,fun xs h => still ⟨xs,h⟩,minimal⟩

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
