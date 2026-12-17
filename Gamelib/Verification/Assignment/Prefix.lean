import Gamelib.Core.Threshold.Prefix
import Gamelib.Verification.Assignment.Isolation

/-! Diagnose the first failing prefix and find all single-row deletions
that repair the full input. A solver must accept the empty list and preserve
success on every sublist. -/

namespace Gamelib.Assignment

variable {A B : Type}

private theorem take_rows (cs : List A) (i : Nat) (bound : i ≤ cs.length) :
    (List.range i).filterMap (fun j => cs[j]?) = cs.take i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.filterMap_append,ih (by omega),
      List.take_succ_eq_append_getElem bound]
    simp [List.getElem?_eq_getElem bound]

private theorem erase_rows (cs : List A) (i n : Nat) (h : i < n)
    (bound : n ≤ cs.length) :
    ((List.range n).filter (· != i)).filterMap (fun j => cs[j]?) = (cs.take n).eraseIdx i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.filterMap_append,
      List.take_succ_eq_append_getElem bound]
    by_cases eq : i = n
    · subst i
      rw [List.eraseIdx_append_of_length_le (by simp; omega)]
      have same : (List.range n).filter (· != n) = List.range n := by
        apply List.filter_eq_self.mpr
        intro j m
        simp [Nat.ne_of_lt (List.mem_range.mp m)]
      rw [same,take_rows _ _ (by omega)]
      simp [Nat.min_eq_left (show n ≤ cs.length by omega)]
    · rw [List.eraseIdx_append_of_lt_length (by simp; omega),ih (by omega) (by omega)]
      simp [Ne.symm eq,List.getElem?_eq_getElem bound]

variable (solve : List A → Option B) (rows : List A)

/-- Return one irreducible conflict in the first failing prefix, or `none`
on success. Indices start at zero and follow input order. The final index
is the blocking row. Other conflicts may use fewer rows. -/
def prefixConflict? : Option (List Nat) :=
  match Threshold.checkPrefixes solve rows with
  | .ok _ => none
  | .error i =>
    let table := rows.toArray
    some (isolate (fun ids => (solve (ids.filterMap fun j => table[j]?)).isSome) (List.range (i+1)))

/-- Return all indices whose individual deletion repairs the entire input.
Return `none` on success and `some []` when no single deletion suffices. -/
def singleRepairs? : Option (List Nat) :=
  (prefixConflict? solve rows).map fun ids =>
    ids.filter fun i => (solve (rows.eraseIdx i)).isSome

variable (P : List A → Prop) (check : ∀ xs, (solve xs).isSome ↔ P xs)
  (empty : P []) (down : ∀ {xs ys}, ys.Sublist xs → P xs → P ys)

include check empty down

private theorem blocked {i : Nat} (hit : Threshold.checkPrefixes solve rows = .error i) :
    i < rows.length ∧ ∀ n, P (rows.take n) ↔ n ≤ i := by
  have spec := Threshold.checkPrefixes_spec solve rows (fun xs result => solve xs = some result)
    (by intro xs; cases solve xs <;> simp)
    (Option.isSome_iff_exists.mp ((check []).mpr empty)) (by
      intro xs result ok n
      apply Option.isSome_iff_exists.mp
      exact (check _).mpr (down (List.take_sublist n xs) ((check xs).mp (by simp [ok]))))
  rw [hit] at spec
  exact ⟨spec.1,fun n => (check _).symm.trans (Option.isSome_iff_exists.trans (spec.2 n))⟩

theorem prefixConflict_spec :
    let feasible := fun ids : List Nat => P (ids.filterMap fun j => rows[j]?)
    match prefixConflict? solve rows with
    | none => P rows
    | some ids =>
      (∃ i pre, Threshold.checkPrefixes solve rows = .error i ∧ ids = pre ++ [i] ∧
        pre.Sublist (List.range i)) ∧
      ¬ feasible ids ∧ ∀ ys, ys.Sublist ids → ys.length < ids.length → feasible ys := by
  let feasible := fun ids : List Nat => P (ids.filterMap fun j => rows[j]?)
  have restrict {xs ys : List Nat} (sub : ys.Sublist xs) (ok : feasible xs) : feasible ys :=
    down (sub.filterMap _) ok
  simp only [prefixConflict?,List.getElem?_toArray]
  cases e : Threshold.checkPrefixes solve rows with
  | error i =>
    obtain ⟨bound,exactPrefix⟩ := blocked solve rows P check empty down e
    have fail : ¬ feasible (List.range (i+1)) := by
      simp only [feasible,take_rows rows (i+1) bound,exactPrefix]
      omega
    have pass : feasible (List.range i) := by
      simp only [feasible,take_rows rows i (by omega),exactPrefix,Nat.le_refl]
    let test := fun ids : List Nat =>
      (solve (ids.filterMap fun j => rows[j]?)).isSome
    obtain ⟨sub,bad,minimal⟩ := isolate_spec test feasible
      (fun _ => check _) restrict _ fail
    refine ⟨?_,bad,minimal⟩
    rw [List.range_succ] at sub
    obtain ⟨pre,last,eq,earlier,tail⟩ := List.sublist_append_iff.mp sub
    rw [← List.range_succ] at eq
    rcases List.sublist_cons_iff.mp tail with empty | ⟨rest,rfl,sub⟩
    · simp at empty
      subst last
      rw [List.append_nil] at eq
      exact (bad (restrict (eq.symm ▸ earlier) pass)).elim
    · simp at sub
      subst rest
      exact ⟨i,pre,rfl,eq,earlier⟩
  | ok result =>
    apply (check rows).mp
    rw [← Threshold.checkPrefixes_toOption solve rows,e]
    rfl

theorem singleRepairs_spec :
    match singleRepairs? solve rows with
    | none => P rows
    | some ids => ¬P rows ∧ ids.Sublist (List.range rows.length) ∧
        ∀ i, i ∈ ids ↔ i < rows.length ∧ P (rows.eraseIdx i) := by
  have core := prefixConflict_spec solve rows P check empty down
  unfold singleRepairs?
  cases e : prefixConflict? solve rows <;> rw [e] at core
  · exact core
  rename_i ids
  obtain ⟨⟨last,pre,hit,rfl,sub⟩,bad,_⟩ := core
  obtain ⟨lt,prefixes⟩ := blocked solve rows P check empty down hit
  have ordered : (pre ++ [last]).Sublist (List.range rows.length) := by
    apply List.Sublist.trans _ (List.range_sublist.mpr (show last+1 ≤ rows.length from lt))
    rw [List.range_succ]
    exact sub.append_right _
  refine ⟨?_,List.filter_sublist.trans ordered,fun i => ?_⟩
  · have := prefixes rows.length
    rw [List.take_length] at this
    exact fun fit => Nat.not_le_of_gt lt (this.mp fit)
  · simp only [List.mem_filter,check]
    constructor
    · exact fun ⟨m,fit⟩ => ⟨List.mem_range.mp (ordered.subset m),fit⟩
    · rintro ⟨bound,fit⟩
      refine ⟨?_,fit⟩
      apply Classical.byContradiction
      intro absent
      have keep : (pre ++ [last]).filter (· != i) = pre ++ [last] := by
        apply List.filter_eq_self.mpr
        intro j m
        exact bne_iff_ne.mpr (fun eq => absent (eq ▸ m))
      have part := (ordered.filter (· != i)).filterMap (fun j => rows[j]?)
      rw [keep,erase_rows rows i rows.length bound (Nat.le_refl _),List.take_length] at part
      exact bad (down part fit)

end Gamelib.Assignment
