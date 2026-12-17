import Gamelib.Logic.Bands.Basic

/-! Fit independent settings to labeled restrictions in input order. -/

namespace Gamelib.Band
variable {O : Type} (rows : List (Band O))

section Fitting
variable {K : Type} [DecidableEq K] (limits : List (K × Band O)) (target : K → Nat)

/-- Retain restrictions for one setting in input order. -/
def atKey (k : K) :=
  limits.filterMap fun (key,row) => if key = k then some row else none

theorem mem_atKey (k : K) (r : Band O) : r ∈ atKey limits k ↔ (k,r) ∈ limits := by
  simp [atKey,List.mem_filterMap]

namespace Internal
omit [DecidableEq K]

private def checkedRange (k : K) (rs : List (Band O)) :
    Except (K × Band O × Band O) (K × Band Unit) :=
  let range := rs.foldl intersect (⟨"",0,none,()⟩ : Band Unit)
  if range.accepts range.first then .ok (k,range)
  else match conflict rs with
    | some pair => .error (k,pair)
    | none => .ok (k,range)

private theorem checkedRange_eq (k : K) (rs : List (Band O)) :
    checkedRange k rs =
      match conflict rs with
      | some pair => .error (k,pair)
      | none => .ok (k,rs.foldl intersect (⟨"",0,none,()⟩ : Band Unit)) := by
  unfold checkedRange
  dsimp only
  split
  · rename_i pass
    obtain ⟨_,all⟩ := (fold_accepts _ _ _).mp pass
    have spec := conflict_spec rs
    cases eq : conflict rs with
    | none => rfl
    | some pair =>
      rw [eq] at spec
      exact (spec.2.2 _ ⟨all _ spec.1,all _ spec.2.1⟩).elim
  · rfl

def collectRanges (keys : List K) (get : K → List (Band O)) :
    Except (K × Band O × Band O) (List (K × Band Unit)) :=
  keys.mapM fun k => checkedRange k (get k)

theorem collectRanges_eq (keys : List K) (get : K → List (Band O)) :
    collectRanges keys get =
      match keys.findSome? (fun k => (conflict (get k)).map (k,·)) with
      | some bad => .error bad
      | none => .ok (keys.map fun k => (k,(get k).foldl intersect (⟨"",0,none,()⟩ : Band Unit))) := by
  unfold collectRanges
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    rw [List.mapM_cons,checkedRange_eq,ih,List.findSome?_cons]
    cases conflict (get k) with
    | some pair => rfl
    | none =>
      cases keys.findSome? (fun j => (conflict (get j)).map (j,·)) <;> rfl

end Internal

/-- Intersect the rows for each key in first occurrence order. Each result has
an empty label and unit output. On failure, return the same conflict as `fit`. -/
def feasibleRanges :=
  Internal.collectRanges (limits.map Prod.fst).eraseDups (atKey limits)

private def setting (k : K) :=
  let range := (atKey limits k).foldl intersect (⟨"",0,none,()⟩ : Band Unit)
  (range.closest? (target k)).getD (target k)

private def cache (keys : List K) :=
  keys.map fun k => (k,setting limits target k)

private def readCache (entries : List (K × Nat)) (k : K) :=
  match entries.lookup k with
  | some n => n
  | none => target k

private theorem cache_eq (k : K) :
    readCache target (cache limits target (limits.map Prod.fst).eraseDups) k = setting limits target k := by
  have lookup (ks : List K) : readCache target (cache limits target ks) k =
      if k ∈ ks then setting limits target k else target k := by
    unfold readCache cache
    induction ks with
    | nil => simp
    | cons x xs ih =>
      by_cases h : k = x
      · subst x; simp
      · simpa [List.lookup,h,beq_eq_false_iff_ne.mpr h] using ih
  rw [lookup]
  simp only [List.mem_eraseDups]
  split
  · rfl
  · rename_i absent
    have empty : atKey limits k = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r m
      exact absent (List.mem_map.mpr ⟨_,(mem_atKey ..).mp m,rfl⟩)
    simp [setting,empty,closest?,accepts]

/-- Fit independent natural-number settings to labeled ranges. A conflict names
the key and two incompatible rows. Unmentioned keys keep their target values. -/
def fit : Except (K × Band O × Band O) (K → Nat) :=
  let keys := (limits.map Prod.fst).eraseDups
  match keys.findSome? (fun k => (conflict (atKey limits k)).map (k,·)) with
  | some bad => .error bad
  | none =>
    -- Bind the table before constructing the function so lookups share it.
    .ok (readCache target (cache limits target keys))

theorem fit_spec :
    match fit limits target with
    | .error (k,r,s) => (k,r) ∈ limits ∧ (k,s) ∈ limits ∧
        ∀ n, ¬ (r.accepts n ∧ s.accepts n)
    | .ok values =>
      (∀ k r, (k,r) ∈ limits → r.accepts (values k)) ∧
      ∀ k n, (∀ r, (k,r) ∈ limits → r.accepts n) → n ≠ values k →
        (values k - target k) + (target k - values k) < (n - target k) + (target k - n) := by
  let keys := (limits.map Prod.fst).eraseDups
  unfold fit
  dsimp only
  cases h : keys.findSome? (fun k => (conflict (atKey limits k)).map (k,·)) with
  | some bad =>
    obtain ⟨_,k,_,_,hit,_⟩ := List.findSome?_eq_some_iff.mp h
    obtain ⟨⟨r,s⟩,pair,rfl⟩ := Option.map_eq_some_iff.mp hit
    have spec := conflict_spec (atKey limits k)
    rw [pair] at spec
    exact ⟨(mem_atKey ..).mp spec.1,(mem_atKey ..).mp spec.2.1,spec.2.2⟩
  | none =>
    have best (k : K) :
        let v := readCache target (cache limits target keys) k
        (∀ r, (k,r) ∈ limits → r.accepts v) ∧
          ∀ n, (∀ r, (k,r) ∈ limits → r.accepts n) → n ≠ v →
            (v - target k) + (target k - v) < (n - target k) + (target k - n) := by
      have possible : ∃ n, ∀ r ∈ atKey limits k, r.accepts n := by
        by_cases m : k ∈ keys
        · have clean := List.findSome?_eq_none_iff.mp h k m
          have spec := conflict_spec (atKey limits k)
          rw [Option.map_eq_none_iff.mp clean] at spec
          exact spec
        · refine ⟨0,fun r hr => ?_⟩
          exact (m (List.mem_eraseDups.mpr (List.mem_map.mpr
            ⟨_,(mem_atKey ..).mp hr,rfl⟩))).elim
      let range := (atKey limits k).foldl intersect (⟨"",0,none,()⟩ : Band Unit)
      have valid (n) : range.accepts n ↔ ∀ r, (k,r) ∈ limits → r.accepts n := by
        unfold range
        rw [fold_accepts]
        simp only [mem_atKey]
        exact and_iff_right (by simp [accepts])
      have spec := range.closest?_spec (target k)
      dsimp only [keys]
      rw [cache_eq,setting]
      cases eq : range.closest? (target k) <;> rw [eq] at spec
      · obtain ⟨n,ok⟩ := possible
        exact (spec n ((valid n).mpr fun r m => ok r ((mem_atKey ..).mpr m))).elim
      · exact ⟨(valid _).mp spec.1,fun n hn => spec.2 n ((valid _).mpr hn)⟩
    exact ⟨fun k => (best k).1,fun k => (best k).2⟩

/-- Describe the result without referring to the lookup cache. -/
theorem fit_eq :
    fit limits target =
      match (limits.map Prod.fst).eraseDups.findSome? (fun k =>
          (conflict (atKey limits k)).map (k,·)) with
      | some bad => .error bad
      | none => .ok (fun k =>
          let range := (atKey limits k).foldl intersect (⟨"",0,none,()⟩ : Band Unit)
          (range.closest? (target k)).getD (target k)) := by
  unfold fit
  dsimp only
  split
  · rfl
  · exact congrArg Except.ok (funext (cache_eq limits target))

/-- Fit a target to an already intersected range. -/
def Internal.fittedValue (current : K → Nat) (entry : K × Band Unit) :=
  let n := current entry.1
  (entry.2.closest? n).getD n

-- Reuse the intersection from the conflict check without evaluating the
-- caller's target for any key if a later key fails.
private def fitFast : Except (K × Band O × Band O) (K → Nat) := do
  let ranges ← feasibleRanges limits
  let entries := ranges.map fun row => (row.1,Internal.fittedValue target row)
  return readCache target entries

@[csimp] private theorem fit_fast : @fit = @fitFast := by
  funext O K inst limits target
  simp only [fit,fitFast,feasibleRanges,Internal.collectRanges_eq]
  split
  · rfl
  · simp only [bind,Except.bind,pure,Except.pure,List.map_map,Function.comp_def,cache,setting,Internal.fittedValue]

theorem Internal.lookup_fitted (ranges : List (K × Band Unit)) (k : K) :
    ((ranges.map fun row => (row.1,Internal.fittedValue target row)).lookup k).getD (target k) =
      ((ranges.lookup k).bind (fun r => r.closest? (target k))).getD (target k) := by
  induction ranges with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨j,r⟩ := row
    by_cases eq : k = j
    · subst j
      simp [Internal.fittedValue]
    · simp only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
      exact ih

/-- Fitting and looking up the nearest legal value in each prepared range agree.
An absent key keeps its target. -/
theorem fit_ranges_eq :
    fit limits target = (feasibleRanges limits).map fun ranges k =>
      ((ranges.lookup k).bind (fun r => r.closest? (target k))).getD (target k) := by
  rw [fit_fast]
  unfold fitFast
  cases feasibleRanges limits with
  | error => rfl
  | ok ranges =>
    simp only [bind,Except.bind,pure,Except.pure,Except.map]
    apply congrArg Except.ok
    funext k
    rw [← Internal.lookup_fitted]
    unfold readCache
    split <;> rename_i h <;> rw [h] <;> rfl

/-- Successful ranges accept exactly the legal values for each key. Every
range contains its first value. A failure agrees with fitting any target. -/
theorem feasibleRanges_spec :
    match feasibleRanges limits with
    | .error bad => ∀ current : K → Nat, fit limits current = .error bad
    | .ok ranges =>
      ranges.map Prod.fst = (limits.map Prod.fst).eraseDups ∧
      ∀ k range, (k,range) ∈ ranges → range.accepts range.first ∧
        ∀ n, range.accepts n ↔ ∀ r, (k,r) ∈ limits → r.accepts n := by
  rw [feasibleRanges,Internal.collectRanges_eq]
  cases clean : (limits.map Prod.fst).eraseDups.findSome?
      (fun k => (conflict (atKey limits k)).map (k,·)) with
  | some bad =>
    intro current
    simp only [fit,clean]
  | none =>
    refine ⟨by simp [List.map_map,Function.comp_def],?_⟩
    intro k range mem
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
    cases eq
    have valid := conflict_spec (atKey limits k)
    have no := List.findSome?_eq_none_iff.mp clean k hj
    rw [Option.map_eq_none_iff.mp no] at valid
    obtain ⟨n,ok⟩ := valid
    let base : Band Unit := ⟨"",0,none,()⟩
    let out := (atKey limits k).foldl intersect base
    have pass : out.accepts out.first := by
      apply Classical.byContradiction
      intro h
      have spec := base.common_spec (atKey limits k)
      unfold common at spec
      dsimp only at spec
      rw [ite_eq_right h] at spec
      exact spec n ⟨by simp [base,accepts],ok⟩
    refine ⟨pass,fun m => ?_⟩
    rw [fold_accepts]
    simp only [mem_atKey]
    exact and_iff_right (by simp [accepts])

end Fitting

end Gamelib.Band
