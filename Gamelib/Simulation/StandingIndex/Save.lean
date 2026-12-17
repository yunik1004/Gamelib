import Gamelib.Simulation.StandingIndex.Basic
import Std.Data.HashMap

/-! Save relationship rows, validate a checkpoint and resume the simulation. -/

namespace Gamelib.Standing
namespace Index

variable {K C : Type} [DecidableEq K] [Hashable K] [DecidableEq C]
variable {rules : K → Standing C}

/-- Save stored entries in hash table traversal order. -/
def save (s : Index rules) := s.table.toList

/-- Sort stored rows by key without changing the order of causes within a row.
Use a total, transitive, antisymmetric comparison to make the result independent
of hash table traversal. Tied keys retain their traversal order. -/
def saveSorted (s : Index rules) (le : K → K → Bool) :=
  s.save.mergeSort fun a b => le a.1 b.1

omit [DecidableEq C] in
theorem saveSorted_perm (s : Index rules) (le : K → K → Bool) :
    (s.saveSorted le).Perm s.save :=
  List.mergeSort_perm _ _

omit [DecidableEq C] in
/-- Sorted snapshots agree exactly when both tables store the same keys and
entries, including cause order and explicitly stored initial values. -/
theorem saveSorted_eq_iff (a b : Index rules) (le : K → K → Bool)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (total : ∀ x y, (le x y || le y x) = true)
    (antisymm : ∀ x y, le x y → le y x → x = y) :
    a.saveSorted le = b.saveSorted le ↔ ∀ k : K, a.table[k]? = b.table[k]? := by
  let cmp := fun x y : K × Entry C => le x.1 y.1
  have pa := List.mergeSort_perm a.table.toList cmp
  have pb := List.mergeSort_perm b.table.toList cmp
  constructor
  · intro eq k
    change a.table.toList.mergeSort cmp = b.table.toList.mergeSort cmp at eq
    exact (Std.HashMap.Equiv.of_toList_perm (pa.symm.trans (eq.symm ▸ pb))).getElem?_eq
  · intro eq
    have sorted := List.pairwise_mergeSort (le := cmp)
      (fun x y z => trans x.1 y.1 z.1) (fun x y => total x.1 y.1)
    have perm := (Std.HashMap.Equiv.of_forall_getElem?_eq eq).toList_perm
    refine List.Perm.eq_of_pairwise ?_ (sorted _) (sorted _) (pa.trans (perm.trans pb.symm))
    rintro ⟨k, v⟩ ⟨j, w⟩ hv hw kj jk
    have key := antisymm k j kj jk
    subst j
    have av := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (pa.mem_iff.mp hv)
    have bw := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (pb.mem_iff.mp hw)
    exact Prod.ext rfl (Option.some.inj (av.symm.trans ((eq k).trans bw)))

/-- Require unique keys, legal levels and distinct causes within each row.
These checks cannot establish that the save contains every previously stored key. -/
def Accepts (rules : K → Standing C) (rows : List (K × Entry C)) : Prop :=
  (rows.map Prod.fst).Nodup ∧ ∀ p ∈ rows, WellFormed (rules p.1) p.2

instance (rules : K → Standing C) (rows : List (K × Entry C)) :
    Decidable (Accepts rules rows) := by
  unfold Accepts
  infer_instance

omit [DecidableEq C] in
private theorem lookup_row {rows : List (K × Entry C)} (ok : Accepts rules rows)
    {k : K} {e : Entry C} (mem : (k,e) ∈ rows) :
    (Std.HashMap.ofList rows)[k]? = some e := by
  apply Std.HashMap.getElem?_ofList_of_mem (by simp : (k == k) = true) _ mem
  have h := ok.1
  simp only [List.Nodup,List.pairwise_map] at h
  simpa using h

omit [DecidableEq C] in
private theorem absent_row {rows : List (K × Entry C)} {k : K}
    (absent : k ∉ rows.map Prod.fst) : (Std.HashMap.ofList rows)[k]? = none :=
  Std.HashMap.getElem?_ofList_of_contains_eq_false (by simpa using absent)

private def build (rows : List (K × Entry C)) (ok : Accepts rules rows) : Index rules :=
  ⟨Std.HashMap.ofList rows,by
    intro k
    by_cases h : k ∈ rows.map Prod.fst
    · obtain ⟨⟨a,e⟩,mem,rfl⟩ := List.mem_map.mp h
      rw [lookup_row ok mem]
      exact ok.2 _ mem
    · rw [absent_row h]
      exact ⟨(rules k).bounds,by simp [start]⟩⟩

/-- Reject ambiguous rows, invalid levels and duplicate history IDs. -/
def load? (rules : K → Standing C) (rows : List (K × Entry C)) : Option (Index rules) :=
  if ok : Accepts rules rows then some (build rows ok) else none

namespace Internal
section Loading
variable {E : Type} (duplicate : Nat → K → E) (check : Nat → K → Entry C → Option E)

/-- Scan rows until the first repeated key or row error. Successful rows
become the restored table. -/
@[specialize] def collect (table : Std.HashMap K (Entry C)) (i : Nat) :
    List (K × Entry C) → Except E (Std.HashMap K (Entry C))
  | [] => .ok table
  | (k,e) :: rows =>
    let (seen,next) := table.containsThenInsert k e
    if seen then .error (duplicate i k)
    else match check i k e with
      | some issue => .error issue
      | none => collect next (i+1) rows

variable (rules : K → Standing C)
    (spec : ∀ i k e, check i k e = none ↔ WellFormed (rules k) e)

include spec in
omit [DecidableEq C] in
private theorem collect_iff (rows : List (K × Entry C)) (table result : Std.HashMap K (Entry C))
    (i : Nat) :
    collect duplicate check table i rows = .ok result ↔
      Accepts rules rows ∧ (∀ k ∈ rows.map Prod.fst, k ∉ table) ∧
        table.insertMany rows = result := by
  induction rows generalizing table i with
  | nil => simp [collect,Accepts]
  | cons p rows ih =>
    obtain ⟨k,e⟩ := p
    rw [collect]
    dsimp only
    rw [Std.HashMap.containsThenInsert_fst,Std.HashMap.containsThenInsert_snd]
    split
    · simp_all [Accepts]
    cases h : check i k e with
    | none =>
      have valid := (spec i k e).mp h
      simp [ih,Accepts,Std.HashMap.insertMany_cons]
      grind
    | some issue =>
      have invalid : ¬ WellFormed (rules k) e := by simp [← spec i,h]
      simp [Accepts,invalid]

include spec in
omit [DecidableEq C] in
private theorem collected (rows : List (K × Entry C)) (table : Std.HashMap K (Entry C)) :
    collect duplicate check ∅ 0 rows = .ok table ↔
      Accepts rules rows ∧ Std.HashMap.ofList rows = table := by
  simp [collect_iff duplicate check rules spec,Std.HashMap.ofList_eq_insertMany_empty]

/-- Turn the collected table into an index using the row validator's specification. -/
@[inline] def restore (rows : List (K × Entry C)) : Except E (Index rules) :=
  match h : collect duplicate check ∅ 0 rows with
  | .error issue => .error issue
  | .ok table => .ok ⟨table, by
    obtain ⟨ok,eq⟩ := (collected duplicate check rules spec rows table).mp h
    rw [← eq]
    exact (build rows ok).valid⟩

theorem restore_eq (rows : List (K × Entry C)) :
    (restore duplicate check rules spec rows).toOption = load? rules rows := by
  unfold load? restore
  split
  · rename_i issue h
    split
    · rename_i ok
      have got := (collected duplicate check rules spec rows _).mpr ⟨ok,rfl⟩
      rw [h] at got
      contradiction
    · rfl
  · rename_i table h
    obtain ⟨ok,rfl⟩ := (collected duplicate check rules spec rows table).mp h
    rw [dite_eq_left ok]
    rfl

end Loading

section Unreported
variable (valid : ∀ (r : Standing C) (e : Entry C), Decidable (WellFormed r e))

private def checkRow (rules : K → Standing C) (_ : Nat) (k : K) (e : Entry C) : Option Unit :=
  letI := valid (rules k) e
  if WellFormed (rules k) e then none else some ()

omit [DecidableEq C] [DecidableEq K] [Hashable K] in
private theorem checkRow_iff (rules : K → Standing C) (i : Nat) (k : K) (e : Entry C) :
    checkRow valid rules i k e = none ↔ WellFormed (rules k) e := by
  unfold checkRow
  split <;> simp_all

/-- Restore an index without retaining the failure reason. -/
@[inline] def loadFast (rules : K → Standing C) (rows : List (K × Entry C)) :=
  (restore (fun _ _ => ()) (checkRow valid rules) rules (checkRow_iff valid rules) rows).toOption

theorem loadFast_eq (rules : K → Standing C) (rows : List (K × Entry C)) :
    load? rules rows = loadFast valid rules rows :=
  (restore_eq _ _ _ _ _).symm

end Unreported
end Internal

open Internal

private def loadDefault (rules : K → Standing C) (rows : List (K × Entry C)) :=
  loadFast (fun _ _ => inferInstance) rules rows

@[csimp] private theorem load_eq : @load? = @loadDefault := by
  funext K C dec hash eq rules rows
  exact loadFast_eq _ rules rows

theorem load_iff (rules : K → Standing C) (rows : List (K × Entry C)) :
    (load? rules rows).isSome ↔ Accepts rules rows := by
  simp [load?]

omit [DecidableEq C] in
theorem accepts_save (s : Index rules) : Accepts rules s.save := by
  constructor
  · rw [save,Std.HashMap.map_fst_toList_eq_keys]
    exact Std.HashMap.nodup_keys
  · rintro ⟨k,e⟩ mem
    have h := s.valid k
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem] at h
    exact h

/-- Reordering a checkpoint preserves the distinction between an absent key
and an explicitly stored starting entry. -/
theorem load_table_perm (s : Index rules) {rows : List (K × Entry C)} (p : rows.Perm s.save) :
    ∃ t, load? rules rows = some t ∧ ∀ k : K, t.table[k]? = s.table[k]? := by
  have ok : Accepts rules rows :=
    ⟨(p.map Prod.fst).nodup_iff.mpr s.accepts_save.1,
     fun pair h => s.accepts_save.2 pair (p.mem_iff.mp h)⟩
  refine ⟨build rows ok, by rw [load?,dite_eq_left ok], ?_⟩
  intro k
  cases h : s.table[k]? with
  | some e =>
    have mem := p.mem_iff.mpr (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    simp only [build,lookup_row ok mem]
  | none =>
    have absent : k ∉ rows.map Prod.fst := by
      intro mem
      obtain ⟨⟨a,e⟩,ha,rfl⟩ := List.mem_map.mp ((p.map Prod.fst).mem_iff.mp mem)
      have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp ha
      simp_all
    simp only [build,absent_row absent]

theorem load_perm (s : Index rules) {rows : List (K × Entry C)} (p : rows.Perm s.save) :
    (load? rules rows).map read = some s.read := by
  obtain ⟨t,load,same⟩ := s.load_table_perm p
  rw [load,Option.map_some]
  exact congrArg some (funext fun k => by simp only [read,same])

theorem load_saveSorted (s : Index rules) (le : K → K → Bool) :
    (load? rules (s.saveSorted le)).map read = some s.read :=
  s.load_perm (s.saveSorted_perm le)

/-- Loading any permutation of a snapshot and saving in key order reproduces
the same sorted rows. -/
theorem saveSorted_load_perm (s : Index rules) {rows : List (K × Entry C)}
    (p : rows.Perm s.save) (le : K → K → Bool)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (total : ∀ x y, (le x y || le y x) = true)
    (antisymm : ∀ x y, le x y → le y x → x = y) :
    (load? rules rows).map (fun t => t.saveSorted le) = some (s.saveSorted le) := by
  obtain ⟨t,load,same⟩ := s.load_table_perm p
  rw [load,Option.map_some,(t.saveSorted_eq_iff s le trans total antisymm).mpr same]

theorem load_save (s : Index rules) :
    (load? rules s.save).map read = some s.read :=
  s.load_perm (List.Perm.refl _)

/-- Every permutation of a checkpoint preserves future lookups and the ordered
sequence of change reports. -/
theorem resume_perm (s : Index rules) {rows : List (K × Entry C)} (p : rows.Perm s.save)
    (scenes : List (List (K × C))) :
    ((load? rules rows).bind fun t => (system rules).runFrom t scenes).map
        (fun c => (⟨c.state.read,c.signals⟩ : Change (K → Entry C) (K × Report C))) =
    (Standing.system rules).runFrom s.read scenes := by
  have h := s.load_perm p
  cases load : load? rules rows with
  | none => simp [load] at h
  | some t =>
    simp [load] at h
    rw [Option.bind_some,← run_eq,h]

/-- Restoring a snapshot preserves every future lookup and the full ordered
sequence of change reports, regardless of the table's internal layout. -/
theorem resume_eq (s : Index rules) (scenes : List (List (K × C))) :
    ((load? rules s.save).bind fun t => (system rules).runFrom t scenes).map
        (fun c => (⟨c.state.read,c.signals⟩ : Change (K → Entry C) (K × Report C))) =
    (Standing.system rules).runFrom s.read scenes :=
  s.resume_perm (List.Perm.refl _) scenes

theorem resume_sorted_eq (s : Index rules) (le : K → K → Bool)
    (scenes : List (List (K × C))) :
    ((load? rules (s.saveSorted le)).bind fun t => (system rules).runFrom t scenes).map
        (fun c => (⟨c.state.read,c.signals⟩ : Change (K → Entry C) (K × Report C))) =
    (Standing.system rules).runFrom s.read scenes :=
  s.resume_perm (s.saveSorted_perm le) scenes

end Index
end Gamelib.Standing
