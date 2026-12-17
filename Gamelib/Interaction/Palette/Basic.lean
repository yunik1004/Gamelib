import Gamelib.Core.Foundation.Sum
import Gamelib.Core.IndexedSearch
import Gamelib.Interaction.SRGB

/-! Audit shared color roles and reason about contrast at different precisions. -/

namespace Gamelib

/-- Contrast requirements can share roles across widgets and interaction states. -/
structure Palette (Role : Type) where
  pairs : List (Role × Role × Rat)
  original : Role → RGB
  choices : Role → List RGB
  iterations : Nat := 24

namespace Palette

variable {R : Type} (p : Palette R)

/-- Keep the original order of failing, invalid and unresolved requirements. -/
def issues (colors : R → RGB) :=
  p.pairs.filterMap fun (a,b,r) =>
    let v := SRGB.contrast (colors a) (colors b) r p.iterations
    if v == .pass then none else some (a,b,r,v)

/-- A nonpassing contrast verdict at a zero-based position in the declared pairs. -/
structure Issue (Role : Type) where
  pairIndex : Nat
  left : Role
  right : Role
  minimum : Rat
  verdict : SRGB.Verdict
  deriving DecidableEq, Repr

private def inspectPair (colors : R → RGB) (pair : R × R × Rat) (i : Nat) : Option (Issue R) :=
  let (a,b,r) := pair
  let v := SRGB.contrast (colors a) (colors b) r p.iterations
  if v == .pass then none else some ⟨i,a,b,r,v⟩

/-- Report every nonpassing pair in declaration order, including repeated pairs. -/
def indexedIssues (colors : R → RGB) : List (Issue R) :=
  p.pairs.zipIdx.filterMap fun (pair,i) => p.inspectPair colors pair i

/-- Stop at the first failed, unresolved or invalid comparison. Check the supplied
colors without consulting the replacement choices. -/
def firstIssue? (colors : R → RGB) : Option (Issue R) :=
  findSomeIndexed? (fun _ => true) (p.inspectPair colors) 0 p.pairs

variable (colors : R → RGB)

private def collectIssues := filterMapIndexed (p.inspectPair colors) 0 p.pairs

@[csimp] private theorem indexedIssues_fast : @indexedIssues = @collectIssues := by
  funext R p colors
  rw [collectIssues,filterMapIndexed_eq]
  rfl

theorem firstIssue?_eq :
    p.firstIssue? colors = (p.indexedIssues colors).head? :=
  findSomeIndexed?_all _ _ _

theorem indexedIssues_map :
    (p.indexedIssues colors).map (fun x => (x.left,x.right,x.minimum,x.verdict)) =
      p.issues colors := by
  unfold indexedIssues issues
  generalize p.pairs = xs
  generalize 0 = i
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b,r⟩ := x
    by_cases pass : SRGB.contrast (colors a) (colors b) r p.iterations = .pass <;>
      simp [List.zipIdx_cons,inspectPair,pass] at * <;> exact ih _

theorem firstIssue?_eq_none_iff :
    p.firstIssue? colors = none ↔ p.issues colors = [] := by
  rw [firstIssue?_eq,← indexedIssues_map]
  simp

theorem mem_indexedIssues (issue : Issue R) :
    issue ∈ p.indexedIssues colors ↔
      p.pairs[issue.pairIndex]? = some (issue.left,issue.right,issue.minimum) ∧
      SRGB.contrast (colors issue.left) (colors issue.right) issue.minimum p.iterations =
        issue.verdict ∧ issue.verdict ≠ .pass := by
  simp only [indexedIssues,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_getElem?,inspectPair]
  constructor
  · rintro ⟨a,b,r,i,lookup,h⟩
    split at h
    · contradiction
    · rename_i bad
      cases h
      exact ⟨lookup,rfl,by simpa using bad⟩
  · rintro ⟨lookup,eq,bad⟩
    exact ⟨_,_,_,_,lookup,by simp [eq,bad]⟩

theorem indexedIssues_ordered :
    (p.indexedIssues colors).Pairwise (fun a b => a.pairIndex < b.pairIndex) := by
  have order : p.pairs.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
    rw [← List.pairwise_map (f := Prod.snd),List.zipIdx_map_snd]
    exact List.pairwise_lt_range' ..
  apply order.filterMap
  rintro ⟨⟨a,b,r⟩,i⟩ ⟨⟨c,d,s⟩,j⟩ lt x hx y hy
  simp only [inspectPair] at hx hy
  split at hx <;> cases hx
  split at hy <;> cases hy
  exact lt

theorem firstIssue?_eq_some_iff (issue : Issue R) :
    p.firstIssue? colors = some issue ↔
      issue ∈ p.indexedIssues colors ∧
      ∀ other ∈ p.indexedIssues colors, issue.pairIndex ≤ other.pairIndex := by
  have ord := p.indexedIssues_ordered colors
  rw [firstIssue?_eq]
  cases eq : p.indexedIssues colors with
  | nil => simp
  | cons first rest =>
    rw [eq] at ord
    simp only [List.head?_cons,Option.some.injEq,List.mem_cons]
    constructor
    · rintro rfl
      exact ⟨Or.inl rfl,fun x h => by
        rcases h with rfl | m
        · exact Nat.le_refl _
        · exact Nat.le_of_lt ((List.pairwise_cons.mp ord).1 x m)⟩
    · rintro ⟨rfl | m,least⟩
      · rfl
      · have := (List.pairwise_cons.mp ord).1 issue m
        have := least first (Or.inl rfl)
        omega

/-- If the first problem is a definite failure or invalid threshold, increasing
precision cannot change it or introduce an earlier problem. -/
theorem firstIssue?_stable {issue : Issue R} {n : Nat} (le : p.iterations ≤ n)
    (found : p.firstIssue? colors = some issue) (fixed : issue.verdict ≠ .uncertain) :
    ({p with iterations := n}).firstIssue? colors = some issue := by
  obtain ⟨mem,least⟩ := (p.firstIssue?_eq_some_iff colors issue).mp found
  obtain ⟨lookup,eq,bad⟩ := (p.mem_indexedIssues colors issue).mp mem
  rw [firstIssue?_eq_some_iff]
  constructor
  · rw [mem_indexedIssues]
    exact ⟨lookup,(SRGB.contrast_stable _ _ _ le (by rw [eq]; exact fixed)).trans eq,bad⟩
  · intro other h
    rw [mem_indexedIssues] at h
    let old := SRGB.contrast (colors other.left) (colors other.right) other.minimum p.iterations
    apply least {other with verdict := old}
    rw [mem_indexedIssues]
    refine ⟨h.1,rfl,?_⟩
    intro pass
    change old = .pass at pass
    have same := SRGB.contrast_stable (colors other.left) (colors other.right) other.minimum
      le (show old ≠ .uncertain by rw [pass]; decide)
    exact h.2.2 (h.2.1.symm.trans (same.trans pass))

variable [DecidableEq R]

/-- Each role has one decision, in order of first use. -/
def roles := (p.pairs.flatMap fun (a,b,_) => [a,b]).eraseDups

/-- The selected roles occur once each and all declared comparisons pass. -/
def Valid (xs : List (R × RGB)) :=
  xs.map Prod.fst = p.roles ∧
  (∀ x ∈ xs, x.2 ∈ p.choices x.1) ∧
  ∀ x ∈ xs, ∀ y ∈ xs, ∀ r, (x.1,y.1,r) ∈ p.pairs →
    SRGB.contrast x.2 y.2 r p.iterations = .pass

/-- Accept definite passes and unresolved comparisons. -/
def plausible (v : SRGB.Verdict) := v == .pass || v == .uncertain

/-- Check the selected roles and choices with a caller-supplied verdict test. -/
def Matches (test : SRGB.Verdict → Bool) (xs : List (R × RGB)) :=
  xs.map Prod.fst = p.roles ∧
  (∀ x ∈ xs, x.2 ∈ p.choices x.1) ∧
  ∀ x ∈ xs, ∀ y ∈ xs, ∀ r, (x.1,y.1,r) ∈ p.pairs →
    test (SRGB.contrast x.2 y.2 r p.iterations) = true

/-- Sum the prices of the listed role-color choices. A valid assignment lists each role once. -/
def totalPrice (price : R → RGB → Nat) (xs : List (R × RGB)) :=
  sumBy (fun x => price x.1 x.2) xs

/-- Increasing precision preserves a selection whose comparisons all passed. -/
theorem valid_refines {xs : List (R × RGB)} {n : Nat} (le : p.iterations ≤ n) (ok : p.Valid xs) :
    ({p with iterations := n}).Valid xs := by
  refine ⟨ok.1,ok.2.1,fun x hx y hy r pair => ?_⟩
  have pass := ok.2.2 x hx y hy r pair
  exact (SRGB.contrast_stable _ _ _ le (by simp [pass])).trans pass

/-- A selection still plausible at higher precision was already plausible before refinement. -/
theorem plausible_of_refinement {xs : List (R × RGB)} {n : Nat} (le : p.iterations ≤ n)
    (ok : ({p with iterations := n}).Matches plausible xs) : p.Matches plausible xs := by
  refine ⟨ok.1,ok.2.1,fun x hx y hy r pair => ?_⟩
  by_cases h : SRGB.contrast x.2 y.2 r p.iterations = .uncertain
  · simp [plausible,h]
  · rw [← SRGB.contrast_stable _ _ _ le h]
    exact ok.2.2 x hx y hy r pair

theorem valid_plausible {xs : List (R × RGB)} (ok : p.Valid xs) : p.Matches plausible xs := by
  refine ⟨ok.1,ok.2.1,fun x hx y hy r pair => ?_⟩
  simp [plausible,ok.2.2 x hx y hy r pair]

/-- Apply a selection, preserving the original colors of unreferenced roles. -/
def resolve (xs : List (R × RGB)) (a : R) := (xs.lookup a).getD (p.original a)

omit [DecidableEq R] in
theorem issues_empty_iff (colors : R → RGB) :
    p.issues colors = [] ↔ ∀ a b r, (a,b,r) ∈ p.pairs →
      SRGB.contrast (colors a) (colors b) r p.iterations = .pass := by
  simp [issues,List.filterMap_eq_nil_iff]

private theorem selected {xs : List (R × RGB)} (order : xs.map Prod.fst = p.roles) (a : R) (h : a ∈ p.roles) :
    (a,p.resolve xs a) ∈ xs := by
  rw [← order,List.mem_map] at h
  obtain ⟨x,m,eq⟩ := h
  unfold resolve
  cases look : xs.lookup a with
  | none =>
    have := List.lookup_eq_none_iff.mp look x m
    simp [eq] at this
  | some b =>
    obtain ⟨as,bs,rfl,_⟩ := List.lookup_eq_some_iff.mp look
    simp

theorem resolved_matches {xs : List (R × RGB)} {test : SRGB.Verdict → Bool}
    (ok : p.Matches test xs) (a b : R) (r : Rat) (h : (a,b,r) ∈ p.pairs) :
    test (SRGB.contrast (p.resolve xs a) (p.resolve xs b) r p.iterations) := by
  have left : a ∈ p.roles := List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨(a,b,r),h,by simp⟩)
  have right : b ∈ p.roles := List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨(a,b,r),h,by simp⟩)
  exact ok.2.2 _ (p.selected ok.1 a left) _ (p.selected ok.1 b right) r h

theorem resolved_valid {xs : List (R × RGB)} (ok : p.Valid xs) :
    p.issues (p.resolve xs) = [] := by
  have strictMatch : p.Matches (· == .pass) xs := by simpa [Valid,Matches] using ok
  rw [p.issues_empty_iff]
  simpa using p.resolved_matches strictMatch

/-- A color assignment drawn from the declared choices with no definite failures. -/
def Possible : Prop :=
  ∃ colors : R → RGB, (∀ a ∈ p.roles, colors a ∈ p.choices a) ∧
    ∀ a b r, (a,b,r) ∈ p.pairs → plausible (SRGB.contrast (colors a) (colors b) r p.iterations)

theorem possible_iff : p.Possible ↔ ∃ xs, p.Matches plausible xs := by
  constructor
  · rintro ⟨colors,allowed,ok⟩
    refine ⟨p.roles.map (fun a => (a,colors a)),?_,?_,?_⟩
    · simp [List.map_map,Function.comp_def]
    · intro x h
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
      exact allowed a m
    · intro x hx y hy r h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact ok a b r h
  · rintro ⟨xs,ok⟩
    exact ⟨p.resolve xs,fun a m => ok.2.1 _ (p.selected ok.1 a m),p.resolved_matches ok⟩

end Palette
end Gamelib
