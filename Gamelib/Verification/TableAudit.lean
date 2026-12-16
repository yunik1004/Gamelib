import Std.Data.HashMap

namespace Gamelib.TableAudit

/-- Row positions start at zero. Missing rows have no input position. -/
inductive Issue (K V : Type) where
  | unexpected (index : Nat) (key : K) (actual : V)
  | duplicate (index : Nat) (key : K) (actual : V)
  | changed (index : Nat) (key : K) (expected actual : V)
  | missing (key : K) (expected : V)
  deriving DecidableEq, Repr

variable {K V : Type} [DecidableEq K] [Hashable K] [DecidableEq V]
  (expected : Std.HashMap K V)

private def scan (left : Std.HashMap K V) (i : Nat) : List (K × V) → Option (Issue K V)
  | [] => left.toList.head?.map fun p => .missing p.1 p.2
  | (k,v) :: rows =>
    match left[k]? with
    | none =>
      if expected[k]?.isSome then some (.duplicate i k v) else some (.unexpected i k v)
    | some e =>
      if e = v then scan (left.erase k) (i+1) rows else some (.changed i k e v)

/-- Check rows in input order. After all supplied rows match, report any
one remaining key. Its identity depends on the hash table traversal. -/
def diagnose (rows : List (K × V)) := scan expected expected 0 rows

omit [DecidableEq V] in
private theorem distinct (m : Std.HashMap K V) : m.toList.Nodup :=
  Std.HashMap.distinct_keys_toList.imp (by intro a b h e; subst b; simp at h)

omit [DecidableEq V] in
private theorem remove (m : Std.HashMap K V) {k : K} {v : V} (hit : m[k]? = some v) :
    m.toList.Perm ((k,v) :: (m.erase k).toList) := by
  have absent : (k,v) ∉ (m.erase k).toList := by
    simp [Std.HashMap.mem_toList_iff_getElem?_eq_some]
  apply (List.perm_ext_iff_of_nodup (distinct m)
    (List.nodup_cons.mpr ⟨absent,distinct _⟩)).mpr
  rintro ⟨a,b⟩
  by_cases h : k = a
  · subst a
    simp [Std.HashMap.mem_toList_iff_getElem?_eq_some,hit,eq_comm]
  · simp [Std.HashMap.mem_toList_iff_getElem?_eq_some,Std.HashMap.getElem?_erase,h,Ne.symm h]

private theorem scan_iff (rows : List (K × V)) (left : Std.HashMap K V) (i : Nat) :
    scan expected left i rows = none ↔ rows.Perm left.toList := by
  induction rows generalizing left i with
  | nil =>
    rw [scan]
    cases left.toList with
    | nil => simp
    | cons => exact iff_of_false (by simp) (fun h => by cases h.nil_eq)
  | cons p rows ih =>
    obtain ⟨k,v⟩ := p
    have first : ((k,v) :: rows).Perm left.toList → left[k]? = some v :=
      fun h => Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (h.mem_iff.mp (by simp))
    by_cases hit : left[k]? = some v
    · simp only [scan,hit,ite_true,ih]
      exact ⟨fun h => (h.cons _).trans (remove left hit).symm,
        fun h => (h.trans (remove left hit)).cons_inv⟩
    · refine iff_of_false ?_ (fun h => hit (first h))
      rw [scan]
      cases h : left[k]? <;> simp_all
      split <;> simp_all

theorem diagnose_iff (rows : List (K × V)) :
    diagnose expected rows = none ↔ rows.Perm expected.toList :=
  scan_iff expected rows expected 0

def Matches (rows : List (K × V)) : Prop :=
  (rows.map Prod.fst).Nodup ∧ ∀ p ∈ rows, expected[p.1]? = some p.2

/-- Every row preceding the offending row matches a distinct expected key.
A missing key is reported only if the entire input passes this condition. -/
def Evidence (rows : List (K × V)) (issue : Issue K V) : Prop :=
  ∃ before rest, rows = before ++ rest ∧ Matches expected before ∧
    match issue with
    | .unexpected i k v => i = before.length ∧ rest.head? = some (k,v) ∧ expected[k]? = none
    | .duplicate i k v => i = before.length ∧ rest.head? = some (k,v) ∧ k ∈ before.map Prod.fst
    | .changed i k e v => i = before.length ∧ rest.head? = some (k,v) ∧
        k ∉ before.map Prod.fst ∧ expected[k]? = some e ∧ e ≠ v
    | .missing k e => rest = [] ∧ k ∉ before.map Prod.fst ∧ expected[k]? = some e

private theorem scan_evidence (rest before : List (K × V)) (left : Std.HashMap K V)
    (ok : Matches expected before)
    (inv : ∀ k, left[k]? = if k ∈ before.map Prod.fst then none else expected[k]?)
    {issue : Issue K V} (bad : scan expected left before.length rest = some issue) :
    Evidence expected (before ++ rest) issue := by
  induction rest generalizing before left with
  | nil =>
    rw [scan] at bad
    obtain ⟨⟨k,e⟩,head,rfl⟩ := Option.map_eq_some_iff.mp bad
    have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_mem_head? head)
    rw [inv] at hit
    split at hit
    · contradiction
    exact ⟨before,[],rfl,ok,rfl,by assumption,hit⟩
  | cons p rest ih =>
    obtain ⟨k,v⟩ := p
    rw [scan] at bad
    cases hit : left[k]? with
    | none =>
      rw [hit] at bad
      simp only at bad
      rw [inv] at hit
      split at bad
      · cases bad
        exact ⟨before,_,rfl,ok,rfl,rfl,by split at hit <;> simp_all⟩
      · cases bad
        exact ⟨before,_,rfl,ok,rfl,rfl,by simpa using ‹expected[k]?.isSome ≠ true›⟩
    | some e =>
      rw [hit] at bad
      rw [inv] at hit
      split at hit
      · contradiction
      rename_i fresh
      simp only at bad
      split at bad
      · rename_i eq
        subst e
        have next : Matches expected (before ++ [(k,v)]) := by
          rcases ok with ⟨nd,mem⟩
          constructor
          · simp [List.nodup_append,nd]
            grind
          · simp
            grind
        have update : ∀ a, (left.erase k)[a]? =
            if a ∈ (before ++ [(k,v)]).map Prod.fst then none else expected[a]? := by
          intro a
          simp [Std.HashMap.getElem?_erase,inv]
          grind
        simpa using ih _ _ next update (by simpa using bad)
      · cases bad
        exact ⟨before,_,rfl,ok,rfl,rfl,fresh,hit,by assumption⟩

theorem diagnose_evidence {rows : List (K × V)} {issue : Issue K V}
    (bad : diagnose expected rows = some issue) : Evidence expected rows issue := by
  simpa using scan_evidence expected rows [] expected (by simp [Matches]) (by simp) bad

/-- A list of distinct expected keys can be checked in any row order. -/
theorem diagnose_ofList_iff (reference rows : List (K × V))
    (unique : (reference.map Prod.fst).Nodup) :
    diagnose (Std.HashMap.ofList reference) rows = none ↔ rows.Perm reference := by
  have keys : reference.Pairwise (fun a b => (a.1 == b.1) = false) := by
    simpa [List.Nodup,List.pairwise_map] using unique
  have nd : reference.Nodup := keys.imp (by intro a b h e; subst b; simp at h)
  have perm : (Std.HashMap.ofList reference).toList.Perm reference := by
    apply (List.perm_ext_iff_of_nodup (distinct _) nd).mpr
    rintro ⟨k,v⟩
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
    constructor
    · intro hit
      have mem := Std.HashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_exists.mpr ⟨v,hit⟩)
      obtain ⟨⟨x,w⟩,row,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (Std.HashMap.mem_ofList.mp mem))
      rw [Std.HashMap.getElem?_ofList_of_mem (by simp) keys row] at hit
      cases hit
      exact row
    · exact Std.HashMap.getElem?_ofList_of_mem (by simp) keys
  rw [diagnose_iff]
  exact ⟨fun h => h.trans perm,fun h => h.trans perm.symm⟩

end Gamelib.TableAudit
