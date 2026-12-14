import Gamelib.Core.Foundation

namespace Gamelib.AssetPlan

variable {S : Type} [DecidableEq S]

private def requiredPaths (paths : List (List S)) :=
  [] :: paths.map List.dropLast

def ClosedPaths (paths : List (List S)) : Prop :=
  [] ∈ paths ∧ ∀ p ∈ paths, ∀ i < p.length, p.take i ∈ paths

/-- Insert the root and missing ancestors, keeping the first occurrence
of each path in root-to-leaf traversal order. -/
def completePaths (ends : List (List S)) : List (List S) :=
  ([] :: ends.flatMap fun p => (List.range (p.length + 1)).map (fun i => p.take i)).eraseDups

theorem mem_completePaths {ends : List (List S)} {p : List S} :
    p ∈ completePaths ends ↔ p = [] ∨ ∃ q ∈ ends, p <+: q := by
  simp only [completePaths,List.mem_eraseDups,List.mem_cons,List.mem_flatMap,List.mem_map,
    List.mem_range]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨q,m,i,_,rfl⟩
    exact ⟨q,m,List.take_prefix ..⟩
  · rintro ⟨q,m,h⟩
    exact ⟨q,m,p.length,Nat.lt_succ_of_le h.length_le,(List.prefix_iff_eq_take.mp h).symm⟩

theorem completePaths_valid (ends : List (List S)) :
    ClosedPaths (completePaths ends) ∧ (completePaths ends).Nodup := by
  refine ⟨⟨mem_completePaths.mpr (.inl rfl),?_⟩,by unfold completePaths; apply eraseDups_nodup_of_lawful⟩
  intro p m i lt
  rcases mem_completePaths.mp m with rfl | ⟨q,m,h⟩
  · simp at lt
  exact mem_completePaths.mpr (.inr ⟨q,m,(List.take_prefix i p).trans h⟩)

private def grow (full branch ps : List (List S)) :=
  full.filter fun q => ps.contains q || branch.contains q

private def prunedVariants (full base : List (List S)) (keep : List (List S) → Bool) :
    List (List S) → List (List (List S))
  | [] => [full.filter (completePaths base).contains].filter keep
  | p :: rest =>
    let prev := prunedVariants full base keep rest
    ((prev.map (grow full (completePaths [p]))).filter keep ++ prev).eraseDups

private def variants (full base : List (List S)) :=
  prunedVariants full base (fun _ => true)

private theorem variants_cons (full base : List (List S)) (p : List S) (rest : List (List S)) :
    variants full base (p :: rest) =
      (((variants full base rest).map (grow full (completePaths [p]))) ++
        variants full base rest).eraseDups := by
  simp [variants,prunedVariants,List.filter_eq_self.mpr (fun _ _ => rfl)]

private theorem mem_variants (full base opts ps : List (List S)) :
    ps ∈ variants full base opts ↔ ∃ chosen : List (List S), chosen.Sublist opts ∧
      ps = full.filter (completePaths (chosen ++ base)).contains := by
  induction opts generalizing ps with
  | nil =>
    simp [variants,prunedVariants]
  | cons p rest ih =>
    have extend (chosen : List (List S)) :
        full.filter (fun q => (full.filter
          (completePaths (chosen ++ base)).contains).contains q || (completePaths [p]).contains q) =
        full.filter (completePaths ((p :: chosen) ++ base)).contains := by
      apply List.filter_congr
      intro q m
      apply Bool.eq_iff_iff.mpr
      simp [m,mem_completePaths]
      grind
    rw [variants_cons,List.mem_eraseDups,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨xs,m,rfl⟩ | ⟨chosen,sub,rfl⟩)
      · obtain ⟨chosen,sub,rfl⟩ := (ih xs).mp m
        exact ⟨p :: chosen,sub.cons_cons _,extend chosen⟩
      · exact ⟨chosen,sub.cons _,rfl⟩
    · rintro ⟨chosen,sub,rfl⟩
      rcases List.sublist_cons_iff.mp sub with h | ⟨ys,rfl,h⟩
      · exact .inr ⟨chosen,h,rfl⟩
      · exact .inl ⟨_,(ih _).mpr ⟨ys,h,rfl⟩,extend ys⟩

private theorem filter_distinct {A : Type} [BEq A] [LawfulBEq A]
    (keep : A → Bool) (xs : List A) :
    xs.eraseDups.filter keep = (xs.filter keep).eraseDups := by
  suffices ∀ seen : List A, (List.eraseDupsBy.loop (· == ·) xs seen).filter keep =
      List.eraseDupsBy.loop (· == ·) (xs.filter keep) (seen.filter keep) from this []
  induction xs with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    intro seen
    rw [List.eraseDupsBy.loop]
    cases hx : keep x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hx])]
      split <;> simp [ih,hx]
    | true =>
      have same : (seen.filter keep).any (x == ·) = seen.any (x == ·) := by
        apply Bool.eq_iff_iff.mpr
        simp [hx]
      rw [List.filter_cons_of_pos hx,List.eraseDupsBy.loop,same]
      split <;> simp [ih,hx]

private theorem prunedVariants_eq (full base opts : List (List S)) (keep : List (List S) → Bool)
    (down : ∀ {xs ys}, List.Sublist xs ys → keep ys → keep xs) :
    prunedVariants full base keep opts = (variants full base opts).filter keep := by
  induction opts with
  | nil => rfl
  | cons p rest ih =>
    let add := grow full (completePaths [p])
    have eq : (((variants full base rest).filter keep).map add).filter keep =
        ((variants full base rest).map add).filter keep := by
      rw [List.filter_map,List.filter_map,List.filter_filter]
      apply congrArg (List.map add)
      apply List.filter_congr
      intro xs m
      have sub : xs.Sublist (add xs) := by
        apply List.sublist_filter_iff.mpr
        refine ⟨xs,?_,(List.filter_eq_self.mpr ?_).symm⟩
        · obtain ⟨_,_,rfl⟩ := (mem_variants ..).mp m
          exact List.filter_sublist
        · intro q h
          simp [h]
      simp only [Function.comp_apply]
      cases h : keep (add xs) with
      | false => simp
      | true => simp [down sub h]
    rw [prunedVariants,ih,variants_cons,filter_distinct,List.filter_append]
    exact congrArg (fun ys => (ys ++ (variants full base rest).filter keep).eraseDups) eq

/-- Enumerate distinct layouts, trying each optional endpoint before its
omission. Every layout follows the path order of the full design. -/
def pathLayouts (required optional : List (List S)) :=
  variants (completePaths (required ++ optional)) required optional

/-- Discard a layout as soon as it fails a check that adding paths cannot repair. -/
def pathLayoutsWhere (required optional : List (List S)) (keep : List (List S) → Bool)
    (_down : ∀ {xs ys}, List.Sublist xs ys → keep ys → keep xs) :=
  prunedVariants (completePaths (required ++ optional)) required keep optional

theorem pathLayoutsWhere_eq (required optional : List (List S)) (keep : List (List S) → Bool)
    (down : ∀ {xs ys}, List.Sublist xs ys → keep ys → keep xs) :
    pathLayoutsWhere required optional keep down = (pathLayouts required optional).filter keep :=
  prunedVariants_eq _ _ _ _ down

omit [DecidableEq S] in
private theorem cheaper (price : List S → Nat) (budget : Nat) {xs ys : List (List S)}
    (sub : xs.Sublist ys) (ok : decide ((ys.map price).sum ≤ budget)) :
    decide ((xs.map price).sum ≤ budget) := by
  apply decide_eq_true
  refine Nat.le_trans ?_ (of_decide_eq_true ok)
  clear ok
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega

/-- Charge each distinct path once, including the root and implicit parents.
An over-budget layout never generates further candidates. -/
def pathLayoutsWithin (required optional : List (List S)) (price : List S → Nat) (budget : Nat) :=
  pathLayoutsWhere required optional (fun ps => (ps.map price).sum ≤ budget)
    (cheaper price budget)

theorem pathLayoutsWithin_eq (required optional : List (List S)) (price : List S → Nat)
    (budget : Nat) :
    pathLayoutsWithin required optional price budget =
      (pathLayouts required optional).filter (fun ps => (ps.map price).sum ≤ budget) :=
  pathLayoutsWhere_eq _ _ _ (cheaper price budget)

theorem mem_pathLayouts {required optional ps : List (List S)} :
    ps ∈ pathLayouts required optional ↔ ∃ chosen : List (List S), chosen.Sublist optional ∧
      ps = (completePaths (required ++ optional)).filter
        (completePaths (chosen ++ required)).contains :=
  mem_variants ..

theorem pathLayouts_nodup (required optional : List (List S)) :
    (pathLayouts required optional).Nodup := by
  unfold pathLayouts
  cases optional with
  | nil => simp [variants,prunedVariants]
  | cons => rw [variants_cons]; apply eraseDups_nodup_of_lawful

theorem pathLayouts_valid {required optional ps : List (List S)}
    (mem : ps ∈ pathLayouts required optional) :
    ClosedPaths ps ∧ ps.Nodup ∧ required ⊆ ps ∧ ps ⊆ completePaths (required ++ optional) := by
  obtain ⟨chosen,_,rfl⟩ := mem_pathLayouts.mp mem
  obtain ⟨full,unique⟩ := completePaths_valid (required ++ optional)
  have base := (completePaths_valid (chosen ++ required)).1
  simp only [List.subset_def,List.mem_filter,List.contains_iff_mem]
  refine ⟨⟨List.mem_filter.mpr ⟨full.1,List.contains_iff_mem.mpr base.1⟩,?_⟩,
    unique.filter _,?_,fun h => h.1⟩
  · intro p h i lt
    obtain ⟨m,n⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨full.2 p m i lt,
      List.contains_iff_mem.mpr (base.2 p (List.contains_iff_mem.mp n) i lt)⟩
  · intro p h
    exact ⟨mem_completePaths.mpr (.inr ⟨p,List.mem_append_left _ h,List.prefix_rfl⟩),
      mem_completePaths.mpr (.inr ⟨p,List.mem_append_right _ h,List.prefix_rfl⟩)⟩

omit [DecidableEq S] in
private theorem all_prefixes {paths : List (List S)}
    (parents : ∀ q ∈ paths, q.dropLast ∈ paths)
    (p : List S) (mem : p ∈ paths) (i : Nat) (lt : i < p.length) : p.take i ∈ paths := by
  have parent := parents p mem
  by_cases eq : i = p.length - 1
  · simpa [List.dropLast_eq_take,eq] using parent
  · have less : i < p.dropLast.length := by simp; omega
    have h := all_prefixes parents p.dropLast parent i less
    rw [List.dropLast_eq_take,List.take_take,Nat.min_eq_left (by omega)] at h
    exact h
termination_by p.length
decreasing_by simp; omega

/-- Report a missing root first, then the first missing direct parent
in the order its child appears. Duplicate paths do not affect this check. -/
def missingPath? (paths : List (List S)) :=
  (requiredPaths paths).find? (fun p => !paths.contains p)

theorem missingPath?_spec {paths : List (List S)} {p : List S}
    (hit : missingPath? paths = some p) :
    p ∉ paths ∧ (p = [] ∨ ∃ q ∈ paths, q.dropLast = p) := by
  unfold missingPath? at hit
  have absent := List.find?_some hit
  have mem := List.mem_of_find?_eq_some hit
  simp [requiredPaths] at mem
  exact ⟨by simpa using absent,mem⟩

theorem missingPath?_eq_none (paths : List (List S)) :
    missingPath? paths = none ↔ ClosedPaths paths := by
  rw [missingPath?,List.find?_eq_none]
  simp only [requiredPaths,List.forall_mem_cons,List.forall_mem_map]
  simp
  constructor
  · exact fun h => ⟨h.1,all_prefixes h.2⟩
  · intro closed
    refine ⟨closed.1,?_⟩
    rintro (_ | ⟨x,xs⟩) m
    · exact closed.1
    · rw [List.dropLast_eq_take]
      exact closed.2 _ m _ (by simp)

end Gamelib.AssetPlan
