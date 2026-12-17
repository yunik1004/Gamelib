import Gamelib.Core.Foundation.Lists
import Gamelib.Verification.Assignment.Basic

namespace Gamelib.Assignment

variable {A : Type} (compatible : A → A → Bool)

theorem picks_modify (p : A → Bool) (rows : List (List A)) (xs : List A)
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

def Multiplicity.Spec (valid : List A → Prop) : Multiplicity A → Prop
  | .impossible => ∀ xs, ¬ valid xs
  | .unique xs => valid xs ∧
      ∀ ys, valid ys → ys.map key = xs.map key
  | .multiple xs ys => valid xs ∧ valid ys ∧
      ys.map key ≠ xs.map key

/-- Test whether an existing solution can change its key at any row. The
callback must search the full problem with the extra predicate at that row. -/
def Multiplicity.fromFirst (xs : List A)
    (search : Nat → (A → Bool) → Option (List A)) : Multiplicity A :=
  match xs.zipIdx.findSome? (fun (x,i) => search i (fun y => key y != key x)) with
  | none => .unique xs
  | some ys => .multiple xs ys

theorem Multiplicity.fromFirst_spec (valid : List A → Prop) (xs : List A)
    (search : Nat → (A → Bool) → Option (List A))
    (first : valid xs) (len : ∀ ys, valid ys → ys.length = xs.length)
    (correct : ∀ i, i < xs.length → ∀ p, match search i p with
      | none => ∀ ys, valid ys → ∀ y, ys[i]? = some y → ¬ p y
      | some ys => valid ys ∧ ∃ y, ys[i]? = some y ∧ p y) :
    Multiplicity.Spec key valid (Multiplicity.fromFirst key xs search) := by
  unfold Multiplicity.fromFirst
  split
  · rename_i absent
    refine ⟨first,?_⟩
    intro ys ok
    apply List.ext_getElem
    · simp [len ys ok]
    intro i hi hj
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have miss := List.findSome?_eq_none_iff.mp absent (xs[i],i)
      (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj))
    have no := correct i hj (fun y => key y != key xs[i])
    rw [show search i (fun y => key y != key xs[i]) = none from miss] at no
    simpa using no ys ok ys[i] (List.getElem?_eq_getElem hi)
  · rename_i found
    obtain ⟨⟨x,i⟩,mem,hit⟩ := List.exists_of_findSome?_eq_some found
    have atX : xs[i]? = some x := List.mem_zipIdx_iff_getElem?.mp mem
    have spec := correct i (List.getElem?_eq_some_iff.mp atX).choose (fun y => key y != key x)
    dsimp only at hit
    rw [hit] at spec
    obtain ⟨ok,y,atY,ne⟩ := spec
    refine ⟨first,ok,?_⟩
    intro same
    have := congrArg (fun zs => zs[i]?) same
    simp [atX,atY] at this
    simp [this] at ne

/-- Compare solutions by key at each occurrence. Return two witnesses when
the choice of keys is ambiguous. -/
def classifyBy (rows : List (List A)) : Multiplicity A :=
  match solve compatible rows with
  | none => .impossible
  | some xs => Multiplicity.fromFirst key xs (solveAt compatible rows)

theorem classifyBy_sound (rows : List (List A)) :
    Multiplicity.Spec key (Valid compatible rows) (classifyBy compatible key rows) := by
  unfold classifyBy
  cases eq : solve compatible rows with
  | none => exact (solve_none_iff compatible rows).mp eq
  | some xs =>
    have valid := solve_valid compatible eq
    apply Multiplicity.fromFirst_spec key _ _ _ valid
      (fun _ h => h.1.length_eq.trans valid.1.length_eq.symm)
    intro i _ p
    cases h : solveAt compatible rows i p with
    | some => exact solveAt_valid compatible h
    | none =>
      intro ys ok y hy pass
      have hit := (solveAt_iff compatible rows i p).mpr ⟨ys,ok,y,hy,pass⟩
      rw [h] at hit
      contradiction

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

theorem validWith_cons (rows : List (List A)) (r : R) (rest : List R) (xs : List A)
    (lt : (rule r).row < rows.length) :
    ValidWith compatible rule rows (r :: rest) xs ↔
    ValidWith compatible rule (rows.modify (rule r).row (List.filter (rule r).accepts)) rest xs := by
  simp only [ValidWith,Valid,List.forall_mem_cons,picks_modify _ _ _ _ lt,Restriction.Holds]
  grind

/-- Apply the requests in order, retaining the original order inside each row.
A missing row fails the operation. A valid row may become empty. -/
def restrictRows (rows : List (List A)) : List R → Option (List (List A))
  | [] => some rows
  | r :: rest =>
    let req := rule r
    if req.row < rows.length then
      restrictRows (rows.modify req.row (List.filter req.accepts)) rest
    else none

theorem restrictRows_isSome (rows : List (List A)) (requests : List R) :
    (restrictRows rule rows requests).isSome ↔ ∀ r ∈ requests, (rule r).row < rows.length := by
  induction requests generalizing rows with
  | nil => simp [restrictRows]
  | cons r rest ih =>
    simp only [restrictRows,List.forall_mem_cons]
    split <;> simp_all <;> omega

theorem validWith_iff (rows : List (List A)) (requests : List R) (xs : List A) :
    ValidWith compatible rule rows requests xs ↔
      ∃ reduced, restrictRows rule rows requests = some reduced ∧ Valid compatible reduced xs := by
  induction requests generalizing rows with
  | nil => simp [restrictRows,ValidWith]
  | cons r rest ih =>
    rw [restrictRows]
    by_cases lt : (rule r).row < rows.length
    · rw [ite_eq_left lt,validWith_cons _ _ _ _ _ _ lt,ih]
    · rw [ite_eq_right lt]
      refine iff_of_false (fun ok => ?_) (by simp)
      obtain ⟨_,hit,_⟩ := ok.2 r (by simp)
      exact lt (by rw [← ok.1.1.length_eq]; exact (List.getElem?_eq_some_iff.mp hit).choose)

/-- Apply all requests before searching for one complete assignment. -/
def solveWith (rows : List (List A)) : List R → Option (List A) :=
  fun requests => (restrictRows rule rows requests).bind (solve compatible)

theorem solveWith_valid {rows : List (List A)} {requests : List R} {xs : List A}
    (h : solveWith compatible rule rows requests = some xs) :
    ValidWith compatible rule rows requests xs := by
  obtain ⟨reduced,hit,ok⟩ := Option.bind_eq_some_iff.mp h
  exact (validWith_iff ..).mpr ⟨reduced,hit,solve_valid _ ok⟩

theorem solveWith_iff (rows : List (List A)) (requests : List R) :
    (solveWith compatible rule rows requests).isSome ↔
      ∃ xs, ValidWith compatible rule rows requests xs := by
  unfold solveWith
  simp only [validWith_iff]
  cases restrictRows rule rows requests with
  | none => simp
  | some reduced =>
    simp only [Option.bind_some,Option.some.injEq]
    cases h : solve compatible reduced with
    | none => simp [(solve_none_iff _ _).mp h]
    | some xs => exact iff_of_true rfl ⟨xs,reduced,rfl,solve_valid _ h⟩

/-- Distinct keys at row `i` that extend to a full assignment under every request.
Order follows first occurrence after filtering. Invalid indices give an empty list. -/
def supportWith (rows : List (List A)) (requests : List R) (i : Nat) : List K :=
  match restrictRows rule rows requests with
  | none => []
  | some reduced => support compatible key reduced i

theorem mem_supportWith (rows : List (List A)) (requests : List R) (i : Nat) (k : K) :
    k ∈ supportWith compatible key rule rows requests i ↔
      ∃ xs, ValidWith compatible rule rows requests xs ∧ (xs.map key)[i]? = some k := by
  simp only [supportWith,validWith_iff]
  cases restrictRows rule rows requests <;> simp [mem_support]

theorem supportWith_nodup (rows : List (List A)) (requests : List R) (i : Nat) :
    (supportWith compatible key rule rows requests i).Nodup := by
  unfold supportWith
  split
  · exact List.nodup_nil
  · exact (eraseDups_nodup _).filter _

/-- At an existing row, empty support rules out every complete assignment. -/
theorem supportWith_empty_iff (rows : List (List A)) (requests : List R) (i : Nat)
    (inside : i < rows.length) :
    supportWith compatible key rule rows requests i = [] ↔
      ¬∃ xs, ValidWith compatible rule rows requests xs := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro empty ⟨xs,ok⟩
    have size : i < (xs.map key).length := by rw [List.length_map,ok.1.1.length_eq]; exact inside
    exact empty _ ((mem_supportWith ..).mpr ⟨xs,ok,List.getElem?_eq_getElem size⟩)
  · intro impossible k mem
    obtain ⟨xs,ok,_⟩ := (mem_supportWith ..).mp mem
    exact impossible ⟨xs,ok⟩

@[simp] theorem supportWith_nil (rows : List (List A)) (i : Nat) :
    supportWith compatible key rule rows [] i = support compatible key rows i := rfl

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

end Gamelib.Assignment
