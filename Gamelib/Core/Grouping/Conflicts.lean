import Std.Data.HashMap

/-! Find all pairs of occurrences that disagree on the value of a shared key. -/

namespace Gamelib

variable {A K V : Type} [DecidableEq K] [Hashable K] [DecidableEq V]
  (key : A → K) (value : A → V)

private def consistentFrom (seen : Std.HashMap K V) : List A → Bool
  | [] => true
  | x :: xs =>
    match seen[key x]? with
    | some v => v == value x && consistentFrom seen xs
    | none => consistentFrom (seen.insert (key x) (value x)) xs

private theorem consistentFrom_iff (seen : Std.HashMap K V) (xs : List A) :
    consistentFrom key value seen xs ↔
      (∀ x ∈ xs, ∀ v, seen[key x]? = some v → v = value x) ∧
      xs.Pairwise (fun a b => key a = key b → value a = value b) := by
  induction xs generalizing seen with
  | nil => simp [consistentFrom]
  | cons x xs ih =>
    rw [consistentFrom,List.pairwise_cons,List.forall_mem_cons]
    cases h : seen[key x]? with
    | some v =>
      simp only [Bool.and_eq_true,beq_iff_eq,ih]
      grind
    | none =>
      simp only [ih,Std.HashMap.getElem?_insert,beq_iff_eq]
      constructor
      · rintro ⟨agree,tail⟩
        refine ⟨⟨by simp,?_⟩,?_,tail⟩
        · intro y m v hit
          have diff : key x ≠ key y := by grind
          exact agree y m v (by simp [diff,hit])
        · intro y m same
          exact agree y m (value x) (by simp [same])
      · rintro ⟨⟨_,prior⟩,same,tail⟩
        refine ⟨?_,tail⟩
        intro y m v hit
        split at hit
        · cases hit
          exact same y m (by assumption)
        · exact prior y m v hit

/-- Stop when a key takes a second distinct value. Keep only the first value
per key and do not construct a list of conflicting pairs. -/
def consistentBy (xs : List A) := consistentFrom key value ∅ xs

theorem consistentBy_iff (xs : List A) :
    consistentBy key value xs ↔ xs.Pairwise (fun a b => key a = key b → value a = value b) := by
  simp [consistentBy,consistentFrom_iff]

namespace KeyConflicts

-- Runs store positions in input order within a key. Equal values in
-- consecutive runs would force a scan of every position on a constant key.
private abbrev Runs (V : Type) := List (V × List Nat)

private def prepend (v : V) (i : Nat) : Runs V → Runs V
  | [] => [(v,[i])]
  | (w,js) :: rest =>
    if v = w then (v,i :: js) :: rest else (v,[i]) :: (w,js) :: rest

private def others (v : V) (runs : Runs V) :=
  runs.flatMap fun (w,js) => if v = w then [] else js

private theorem others_prepend (v w : V) (i : Nat) (runs : Runs V) :
    others v (prepend w i runs) =
      if v = w then others v runs else i :: others v runs := by
  cases runs with
  | nil => by_cases h : v = w <;> simp [others,prepend,h]
  | cons p rest =>
    obtain ⟨u,js⟩ := p
    by_cases h : v = w <;> by_cases e : w = u <;> simp [others,prepend,h,e] <;> grind

private abbrev State (K V : Type) [DecidableEq K] [Hashable K] :=
  Std.HashMap K (Runs V) × List (Nat × Nat)

private def step (p : A × Nat) (state : State K V) : State K V :=
  let k := key p.1
  let v := value p.1
  let runs := state.1.getD k []
  let hits := (others v runs).map (p.2,·)
  (state.1.insert k (prepend v p.2 runs),hits ++ state.2)

private def scan (ps : List (A × Nat)) : State K V :=
  ps.foldr (step key value) (∅,[])

private def differs (k : K) (v : V) (p : A × Nat) :=
  k == key p.1 && v != value p.1

private theorem lookup (ps : List (A × Nat)) (k : K) (v : V) :
    others v ((scan key value ps).1.getD k []) =
      (ps.filter (differs key value k v)).map Prod.snd := by
  induction ps with
  | nil => simp [scan,others]
  | cons p ps ih =>
    change others v ((step key value p (scan key value ps)).1.getD k []) = _
    simp only [step,Std.HashMap.getD_insert,beq_iff_eq,List.filter_cons]
    by_cases h : key p.1 = k
    · subst k
      by_cases eq : v = value p.1 <;> simp [others_prepend,differs,eq] at ih ⊢ <;> exact ih
    · simp [h,differs,Ne.symm h] at ih ⊢
      exact ih

private def row (ps : List (A × Nat)) (p : A × Nat) :=
  (ps.filter fun q => p.2 < q.2 && differs key value (key p.1) (value p.1) q).map
    fun q => (p.2,q.2)

private theorem scan_eq (xs : List A) (n : Nat) :
    (scan key value (xs.zipIdx n)).2 = (xs.zipIdx n).flatMap (row key value (xs.zipIdx n)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    have later (b : A × Nat) (mem : b ∈ xs.zipIdx (n+1)) : n < b.2 :=
      (List.mem_zipIdx (x := b.1) (i := b.2) mem).1
    rw [List.zipIdx_cons,List.flatMap_cons]
    change (step key value (x,n) (scan key value (xs.zipIdx (n+1)))).2 = _
    simp only [step,lookup,List.map_map,ih]
    congr 1
    · unfold row
      simp only [List.filter_cons,Nat.lt_irrefl,decide_false,Bool.false_and,Bool.false_eq_true,
        ite_false]
      apply congrArg (List.map _)
      apply List.filter_congr
      intro b mem
      simp [later b mem]
    · rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro b mem
      simp [row,Nat.not_lt.mpr (Nat.le_of_lt (later b mem))]

end KeyConflicts

/-- Report every pair of zero-based indices with equal keys and unequal values.
Pairs follow input order by first index, then second index. -/
def conflictingPairsBy (xs : List A) : List (Nat × Nat) :=
  (KeyConflicts.scan key value xs.zipIdx).2

theorem conflictingPairsBy_eq (xs : List A) :
    conflictingPairsBy key value xs = xs.zipIdx.flatMap fun (x,i) =>
      (xs.zipIdx.filter fun (y,j) => i < j && (key x == key y && value x != value y)).map
        fun p => (i,p.2) :=
  KeyConflicts.scan_eq key value xs 0

theorem conflictingPairsBy_eq_nil_iff (xs : List A) :
    conflictingPairsBy key value xs = [] ↔ consistentBy key value xs := by
  rw [conflictingPairsBy_eq,consistentBy_iff,List.pairwise_iff_getElem]
  simp only [List.flatMap_eq_nil_iff,Prod.forall,List.mem_zipIdx_iff_getElem?,
    List.map_eq_nil_iff,List.filter_eq_nil_iff]
  constructor
  · intro h i j hi hj lt
    have pair := h xs[i] i (List.getElem?_eq_getElem hi) xs[j] j (List.getElem?_eq_getElem hj)
    simpa [lt] using pair
  · intro h x i hi y j hj
    obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨v,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    by_cases lt : i < j
    · simpa [lt] using h i j u v lt
    · simp [lt]

end Gamelib
