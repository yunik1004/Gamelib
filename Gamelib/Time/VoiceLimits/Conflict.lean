import Gamelib.Time.VoiceLimits.Basic
import Gamelib.Verification.Assignment.Prefix

/-! Find incompatible voice capacity checks while keeping the recording constraint fixed. -/

namespace Gamelib.VoicePool.Limits

variable (checks : List Limits) (recorded : CapacityMatch := .atLeast 0)

/-- One capacity matches the recording and passes every check. -/
def Feasible : Prop := ∃ k, recorded.accepts k ∧ ∀ c ∈ checks, c.passes k

/-- Least shared capacity compatible with the recording. -/
def feasible? : Option Nat := (shared checks).minimumMatching recorded

theorem feasible_spec :
    match feasible? checks recorded with
    | none => ¬ Feasible checks recorded
    | some n => recorded.accepts n ∧ (∀ c ∈ checks, c.passes n) ∧
        ∀ k, recorded.accepts k → (∀ c ∈ checks, c.passes k) → n ≤ k := by
  have spec := (shared checks).minimumMatching_spec recorded
  unfold feasible?
  cases h : (shared checks).minimumMatching recorded <;> rw [h] at spec <;>
    simpa [Feasible,shared_passes] using spec

theorem feasible?_isSome_iff : (feasible? checks recorded).isSome ↔ Feasible checks recorded := by
  have spec := feasible_spec checks recorded
  cases h : feasible? checks recorded <;> rw [h] at spec
  · exact iff_of_false (by simp) spec
  · exact iff_of_true rfl ⟨_,spec.1,spec.2.1⟩

private theorem empty : Feasible [] recorded := by
  cases recorded with
  | exact n | atLeast n => exact ⟨n,by simp [CapacityMatch.accepts]⟩

private theorem down {xs ys : List Limits} (sub : ys.Sublist xs) (ok : Feasible xs recorded) :
    Feasible ys recorded := by
  obtain ⟨k,matchesRecording,passesAll⟩ := ok
  exact ⟨k,matchesRecording,fun c h => passesAll c (sub.subset h)⟩

private def anySize : Limits := ⟨#[],true⟩

private def includeRow (table : Array Limits) (i : Nat) (base : Limits) :=
  match table[i]? with
  | none => base
  | some row => base.intersect row

private theorem includeRow_passes (table : Array Limits) (i : Nat) (base : Limits) (k : Nat) :
    (includeRow table i base).passes k ↔ base.passes k ∧ ∀ c ∈ table[i]?, c.passes k := by
  unfold includeRow
  cases table[i]? <;> simp [intersect_passes]

-- Each entry carries the shared requirements of all later rows.
private def suffixes (table : Array Limits) (ids : List Nat) :=
  ids.foldr (fun i (acc : Limits × List (Nat × Limits)) =>
    (includeRow table i acc.1,(i,acc.1) :: acc.2)) (anySize,[])

private theorem suffixes_passes (table : Array Limits) (ids : List Nat) (k : Nat) :
    (suffixes table ids).1.passes k ↔
      ∀ c ∈ ids.filterMap (fun j => table[j]?), c.passes k := by
  induction ids with
  | nil => simp [suffixes,anySize,passes]
  | cons i rest ih =>
    change (includeRow table i (suffixes table rest).1).passes k ↔ _
    rw [includeRow_passes,ih,List.filterMap_cons]
    cases table[i]? <;> simp [and_comm]

private def scan (table : Array Limits) (recorded : CapacityMatch) (base : Limits)
    (rev : List Nat) : List (Nat × Limits) → List Nat
  | [] => rev.reverse
  | (i,tail) :: rest =>
    if ((base.intersect tail).minimumMatching recorded).isSome then
      scan table recorded (includeRow table i base) (i :: rev) rest
    else scan table recorded base rev rest

private theorem merge_ok (base tail : Limits) :
    ((base.intersect tail).minimumMatching recorded).isSome ↔
      ∃ k, recorded.accepts k ∧ base.passes k ∧ tail.passes k := by
  have spec := (base.intersect tail).minimumMatching_spec recorded
  cases h : (base.intersect tail).minimumMatching recorded <;>
    rw [h] at spec <;> simp [intersect_passes] at spec ⊢ <;> grind

private theorem scan_eq (table : Array Limits) (ids rev : List Nat)
    (base : Limits) (test : List Nat → Bool)
    (ok : ∀ js, test js ↔ ∃ k, recorded.accepts k ∧ base.passes k ∧
      ∀ c ∈ js.filterMap (fun j => table[j]?), c.passes k) :
    scan table recorded base rev (suffixes table ids).2 =
      rev.reverse ++ Assignment.isolate test ids := by
  induction ids generalizing rev base test with
  | nil => simp [scan,suffixes,show Assignment.isolate test [] = [] from rfl]
  | cons i rest ih =>
    change scan table recorded base rev ((i,(suffixes table rest).1) :: (suffixes table rest).2) = _
    rw [scan,Assignment.isolate_cons]
    have same : ((base.intersect (suffixes table rest).1).minimumMatching recorded).isSome = test rest := by
      apply Bool.eq_iff_iff.mpr
      simp only [merge_ok,ok,suffixes_passes]
    rw [same]
    split
    · rw [ih _ _ (fun js => test (i :: js))]
      · simp
      · intro js
        simp only [ok,includeRow_passes,List.filterMap_cons]
        cases table[i]? <;> simp [and_assoc]
    · exact ih _ _ _ ok

/-- Return zero-based indices of one irreducible conflict in the first failing
prefix. The last index identifies the blocking check. Other conflicts may be smaller. -/
def conflict? : Option (List Nat) :=
  match Threshold.checkPrefixes (fun cs => feasible? cs recorded) checks with
  | .ok _ => none
  | .error i =>
    let table := checks.toArray
    some (scan table recorded anySize [] (suffixes table (List.range (i+1))).2)

/-- Caching suffix intersections preserves the exact indices and deletion
order of the generic isolation algorithm. -/
theorem conflict_eq_prefixConflict :
    conflict? checks recorded = Assignment.prefixConflict? (fun cs => feasible? cs recorded) checks := by
  unfold conflict? Assignment.prefixConflict?
  cases Threshold.checkPrefixes (fun cs => feasible? cs recorded) checks with
  | ok => rfl
  | error i =>
    have eq := scan_eq recorded checks.toArray (List.range (i+1)) [] anySize
      (fun js => (feasible? (js.filterMap fun j => checks.toArray[j]?) recorded).isSome)
      (by intro js; simp [feasible?_isSome_iff,Feasible,anySize,passes])
    exact congrArg some eq

theorem conflict_spec :
    let fits := fun ids : List Nat => Feasible (ids.filterMap fun j => checks[j]?) recorded
    match conflict? checks recorded with
    | none => Feasible checks recorded
    | some ids =>
      (∃ i pre, i < checks.length ∧ (∀ n, Feasible (checks.take n) recorded ↔ n ≤ i) ∧
        ids = pre ++ [i] ∧ pre.Sublist (List.range i)) ∧
      ¬ fits ids ∧ ∀ ys, ys.Sublist ids → ys.length < ids.length → fits ys := by
  have result := Assignment.prefixConflict_spec (fun cs => feasible? cs recorded) checks
    (fun cs => Feasible cs recorded)
    (fun cs => feasible?_isSome_iff cs recorded) (empty recorded) (down recorded)
  rw [conflict_eq_prefixConflict checks recorded]
  cases h : Assignment.prefixConflict? (fun cs => feasible? cs recorded) checks <;> rw [h] at result
  · exact result
  obtain ⟨⟨i,pre,hit,last,sub⟩,rest⟩ := result
  have prefixes := Threshold.checkPrefixes_spec (fun cs => feasible? cs recorded) checks
    (fun cs k => recorded.accepts k ∧ ∀ c ∈ cs, c.passes k) (by
      intro cs
      have spec := feasible_spec cs recorded
      cases eq : feasible? cs recorded <;> rw [eq] at spec
      · exact fun k ok => spec ⟨k,ok⟩
      · exact ⟨spec.1,spec.2.1⟩)
    (empty recorded) (fun ok n => down recorded (List.take_sublist n _) ⟨_,ok⟩)
  rw [hit] at prefixes
  exact ⟨⟨i,pre,prefixes.1,prefixes.2,last,sub⟩,rest⟩

/-- Return every index whose deletion makes the full list feasible.
Return `none` on success and `some []` if no single deletion suffices. -/
def singleRepairs? : Option (List Nat) :=
  (conflict? checks recorded).map fun ids =>
    ids.filter fun i => (feasible? (checks.eraseIdx i) recorded).isSome

theorem singleRepairs_spec :
    match singleRepairs? checks recorded with
    | none => Feasible checks recorded
    | some ids => ¬ Feasible checks recorded ∧ ids.Sublist (List.range checks.length) ∧
        ∀ i, i ∈ ids ↔ i < checks.length ∧ Feasible (checks.eraseIdx i) recorded := by
  have spec := Assignment.singleRepairs_spec (fun cs => feasible? cs recorded) checks
    (fun cs => Feasible cs recorded) (fun cs => feasible?_isSome_iff cs recorded)
    (empty recorded) (down recorded)
  have equal : singleRepairs? checks recorded = Assignment.singleRepairs? (fun cs => feasible? cs recorded) checks := by
    unfold singleRepairs? Assignment.singleRepairs?
    rw [conflict_eq_prefixConflict checks recorded]
  rw [equal]
  cases h : Assignment.singleRepairs? (fun cs => feasible? cs recorded) checks <;>
    rw [h] at spec <;> exact spec

end Gamelib.VoicePool.Limits
