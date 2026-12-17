import Gamelib.Core.Memo
import Gamelib.Logic.Bands.Fitting
import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.Memo
import Gamelib.Core.Grouping.Hashed

/-! Group restrictions once and cache the fitted values by key. -/

namespace Gamelib.Band
variable {O K : Type} [DecidableEq K] [Hashable K]
  (limits : List (K × Band O)) (target : K → Nat)

private def groupLimits : Std.HashMap K (List (Band O)) :=
  groupValuesByKey Prod.fst Prod.snd limits

private theorem groupLimits_eq (k : K) : (groupLimits limits).getD k [] = atKey limits k :=
  groupValuesByKey_snd limits k

/-- List the legal range for each setting using a hash table to group rows.
The result follows first key occurrence order, including on a conflict. -/
def feasibleRangesIndexed :=
  let groups := groupLimits limits
  Internal.collectRanges (distinctFirst (limits.map Prod.fst)) (fun k => groups.getD k [])

@[simp] theorem feasibleRangesIndexed_eq :
    feasibleRangesIndexed limits = feasibleRanges limits := by
  simp only [feasibleRangesIndexed,feasibleRanges,distinctFirst_eq,groupLimits_eq]

/-- Cache one fitted value per legal range. Use the target directly for
keys absent from the result of `feasibleRangesIndexed`. -/
@[noinline] def Internal.fitRanges (ranges : List (K × Band Unit)) : Memoized K Nat :=
  let table := firstByKey Prod.fst (Internal.fittedValue target) ranges
  ⟨fun k => match table[k]? with
    | some value => value
    | none => target k⟩

/-- Fit each requested key against an existing range table. Unlisted keys
keep their target values. -/
@[noinline] def Internal.projectRanges (table : Std.HashMap K (Band Unit)) : Memoized K Nat :=
  ⟨fun k => match table[k]? with
    | some row => Internal.fittedValue target (k,row)
    | none => target k⟩

theorem Internal.projectRanges_eq (ranges : List (K × Band Unit)) :
    Internal.projectRanges target (firstByKey Prod.fst Prod.snd ranges) =
      Internal.fitRanges target ranges := by
  apply congrArg Memoized.mk
  funext k
  simp only [firstByKey_eq]
  cases hit : ranges.find? (fun p => p.1 == k) with
  | none => rfl
  | some p =>
    have pass := List.find?_some hit
    have eq : p.1 = k := eq_of_beq pass
    subst k
    rfl

/-- Fit settings using one hash table of rows during preparation. The returned
function keeps the fitted values and uses the target directly for absent keys.
Conflicts follow the same key and row order as `fit`. -/
def fitIndexed : Except (K × Band O × Band O) (K → Nat) := do
  let ranges ← feasibleRangesIndexed limits
  return (Internal.fitRanges target ranges).run

@[simp] theorem fitIndexed_eq : fitIndexed limits target = fit limits target := by
  rw [fit_ranges_eq]
  unfold fitIndexed
  rw [feasibleRangesIndexed_eq]
  cases feasibleRanges limits with
  | error => rfl
  | ok ranges =>
    simp only [bind,Except.bind,pure,Except.pure,Except.map,Internal.fitRanges,firstByKey_lookup]
    apply congrArg Except.ok
    funext k
    rw [← Internal.lookup_fitted]
    split <;> rename_i h <;> rw [h] <;> rfl

private abbrev Ranges (K : Type) [DecidableEq K] [Hashable K] := Std.HashMap K (Band Unit)

private def current (table : Ranges K) (key : K) :=
  table.getD key ⟨"",0,none,()⟩

-- Keep one intersection per key. Only a failed intersection needs the original
-- rows to identify the two witnesses with the same tie rules as conflict.
private def scanConflict (table : Ranges K) (i : Nat) :
    List (K × Band O) → Option (Nat × K × Band O × Band O)
  | [] => none
  | (k,row) :: rest =>
    let next := (current table k).intersect row
    if next.accepts next.first then scanConflict (table.insert k next) (i+1) rest
    else (conflict (atKey (limits.take (i+1)) k)).map (i,k,·)

/-- Find the zero-based position of the first row that makes simultaneous fitting
impossible. Return the affected key and the conflict for that key through this row.
The scan stops at the first failing prefix. `fitIndexed` orders keys by first appearance. -/
def firstConflict? : Option (Nat × K × Band O × Band O) :=
  scanConflict limits ∅ 0 limits

/-- A single assignment of natural numbers satisfies all the keyed restrictions. -/
def Feasible (rows : List (K × Band O)) : Prop :=
  ∃ values : K → Nat, ∀ k r, (k,r) ∈ rows → r.accepts (values k)

private def reports (rows : List (K × Band O)) : Option (Nat × K × Band O × Band O) → Prop
  | none => Feasible rows
  | some (i,k,a,b) =>
    (∃ row, rows[i]? = some (k,row)) ∧ Feasible (rows.take i) ∧
    conflict (atKey (rows.take (i+1)) k) = some (a,b) ∧ ¬Feasible (rows.take (i+1))

private theorem scanConflict_spec (pre rest : List (K × Band O)) (table : Ranges K)
    (valid : ∀ k, (current table k).accepts (current table k).first)
    (exactly : ∀ k n, (current table k).accepts n ↔ ∀ r, (k,r) ∈ pre → r.accepts n) :
    reports (pre ++ rest) (scanConflict (pre ++ rest) table pre.length rest) := by
  induction rest generalizing pre table with
  | nil =>
    simp only [List.append_nil, scanConflict, reports]
    exact ⟨fun k => (current table k).first, fun k => (exactly k _).mp (valid k)⟩
  | cons item rest ih =>
    obtain ⟨k,row⟩ := item
    let next := (current table k).intersect row
    rw [scanConflict]
    split
    · rename_i ok
      have h := ih (pre ++ [(k,row)]) (table.insert k next) (by
        intro j
        by_cases eq : j = k
        · subst j
          simpa [current, next] using ok
        · simpa [current, Std.HashMap.getD_insert, Ne.symm eq] using valid j) (by
        intro j n
        by_cases eq : j = k
        · subst j
          have e := exactly k n
          unfold current at e
          simp [current, next, intersect_accepts, e, or_imp, forall_and]
        · simpa [current, Std.HashMap.getD_insert, eq, Ne.symm eq] using exactly j n)
      simpa using h
    · rename_i bad
      let prefixRows := pre ++ [(k,row)]
      have fail : ¬ ∃ n, ∀ r ∈ atKey prefixRows k, r.accepts n := by
        rintro ⟨n,ok⟩
        have hit : next.accepts n := (intersect_accepts ..).mpr
          ⟨(exactly k n).mpr fun r m => ok r ((mem_atKey ..).mpr (List.mem_append_left _ m)),
            ok row ((mem_atKey ..).mpr (by simp [prefixRows]))⟩
        change ¬ next.accepts next.first at bad
        cases e : next.stop <;> simp [accepts,e] at hit bad <;> omega
      have cut : (pre ++ (k,row) :: rest).take (pre.length+1) = prefixRows := by
        simp [prefixRows,List.take_append]
        exact List.take_of_length_le (by omega)
      rw [cut]
      have spec := conflict_spec (atKey prefixRows k)
      cases h : conflict (atKey prefixRows k) with
      | none => rw [h] at spec; exact (fail spec).elim
      | some pair =>
        obtain ⟨a,b⟩ := pair
        simp only [Option.map_some, reports, cut]
        refine ⟨⟨row,by simp⟩, ?_, h, ?_⟩
        · rw [List.take_left]
          exact ⟨fun j => (current table j).first, fun j => (exactly j _).mp (valid j)⟩
        · rintro ⟨values,good⟩
          exact fail ⟨values k,fun r m => good k r ((mem_atKey ..).mp m)⟩

/-- A successful prefix admits one simultaneous setting for every key. At the
reported row, the prefix including that row admits no such setting. -/
theorem firstConflict?_spec :
    match firstConflict? limits with
    | none => ∃ values : K → Nat, ∀ k r, (k,r) ∈ limits → r.accepts (values k)
    | some (i,k,a,b) =>
      (∃ row, limits[i]? = some (k,row)) ∧
      (∃ values : K → Nat, ∀ j r, (j,r) ∈ limits.take i → r.accepts (values j)) ∧
      conflict (atKey (limits.take (i+1)) k) = some (a,b) ∧
      ¬∃ values : K → Nat, ∀ j r, (j,r) ∈ limits.take (i+1) → r.accepts (values j) := by
  have h : reports limits (firstConflict? limits) :=
    scanConflict_spec [] limits ∅ (by simp [current, accepts]) (by simp [current, accepts])
  cases eq : firstConflict? limits <;> rw [eq] at h <;> exact h

/-- The two witnesses are incompatible and include the row that triggered the
failure. A single empty row may serve as both witnesses. -/
theorem firstConflict?_witness {i : Nat} {k : K} {a b : Band O}
    (found : firstConflict? limits = some (i,k,a,b)) :
    (limits[i]? = some (k,a) ∨ limits[i]? = some (k,b)) ∧
      ∀ n, ¬ (a.accepts n ∧ b.accepts n) := by
  have spec := firstConflict?_spec limits
  rw [found] at spec
  obtain ⟨⟨row,atRow⟩,⟨values,ok⟩,pair,_⟩ := spec
  have h := conflict_spec (atKey (limits.take (i+1)) k)
  rw [pair] at h
  obtain ⟨ha,hb,bad⟩ := h
  refine ⟨?_,bad⟩
  rw [mem_atKey, List.take_add_one, atRow] at ha hb
  simp only [Option.toList_some, List.mem_append, List.mem_singleton] at ha hb
  rcases ha with earlier | hit
  · rcases hb with previous | hit
    · exact (bad _ ⟨ok k a earlier,ok k b previous⟩).elim
    · exact Or.inr (hit ▸ atRow)
  · exact Or.inl (hit ▸ atRow)

/-- The scan finds no conflict exactly when all restrictions can hold together. -/
theorem firstConflict?_eq_none_iff : firstConflict? limits = none ↔ Feasible limits := by
  have spec := firstConflict?_spec limits
  cases h : firstConflict? limits with
  | none => rw [h] at spec; exact iff_of_true rfl spec
  | some result =>
    obtain ⟨i,k,a,b⟩ := result
    rw [h] at spec
    refine iff_of_false (by simp) ?_
    rintro ⟨values,ok⟩
    exact spec.2.2.2 ⟨values,fun j r m => ok j r (List.mem_of_mem_take m)⟩

end Gamelib.Band
