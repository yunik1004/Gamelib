import Gamelib.Verification.Assignment.Isolation
import Gamelib.Presentation.Assembly.Audit

/-! Find compatible variants and explain conflicting requirements. -/

namespace Gamelib

/-- Match a single variant across a list of named mount requirements. -/
inductive VariantMatch (I S V A : Type) where
  | invalid (issues : List (AssetIssue I S))
  | noVariants
  | matches (variants : List V)
  | conflict (requirements : List A)
  deriving Repr, DecidableEq

namespace Assembly
variable {I S D R V A : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (test : R → Asset I D → Bool)
  (variants : List V) (spec : V → A → MountSpec I S R)

private def candidates (items : List A) :=
  variants.filter fun v => items.all fun a => (parts.checkMount test (spec v a)).isEmpty

private theorem mem_candidates (items : List A) (v : V) :
    v ∈ parts.candidates test variants spec items ↔
      v ∈ variants ∧ ∀ a ∈ items, parts.Meets test (spec v a) := by
  simp [candidates,checkMount_iff]

/-- Filter variants for repeated state checks. Invalid assemblies admit no
variants. Use `matchVariants` for structural diagnostics and conflict details. -/
def viableVariants (items : List A) :=
  if parts.issues.isEmpty then parts.candidates test variants spec items else []

theorem mem_viableVariants (items : List A) (v : V) :
    v ∈ parts.viableVariants test variants spec items ↔
      v ∈ variants ∧ parts.audit test (items.map (spec v)) = [] := by
  unfold viableVariants
  split <;> simp_all [mem_candidates,audit_iff]

/-- Keep all matching variants in input order. If none match, isolate a
conflicting subset of the requirements. Check the assembly structure once. -/
def matchVariants (items : List A) : VariantMatch I S V A :=
  let errors := parts.issues
  if !errors.isEmpty then .invalid errors
  else if variants.isEmpty then .noVariants
  else
    let viable := parts.candidates test variants spec
    let hits := viable items
    if hits.isEmpty then .conflict (Assignment.isolate (fun xs => !(viable xs).isEmpty) items)
    else .matches hits

theorem matchVariants_spec (items : List A) :
    let fits := fun v xs => v ∈ variants ∧ ∀ a ∈ xs, parts.Meets test (spec v a)
    match parts.matchVariants test variants spec items with
    | .invalid errors => errors = parts.issues ∧ errors ≠ []
    | .noVariants => parts.issues = [] ∧ variants = []
    | .matches hits => parts.issues = [] ∧ hits ≠ [] ∧ hits.Sublist variants ∧
        ∀ v, v ∈ hits ↔ fits v items
    | .conflict core => parts.issues = [] ∧ core.Sublist items ∧ core ≠ [] ∧
        (¬ ∃ v, fits v core) ∧
        ∀ ys, ys.Sublist core → ys.length < core.length → ∃ v, fits v ys := by
  let viable := parts.candidates test variants spec
  let P := fun xs : List A => ∃ v, v ∈ variants ∧ ∀ a ∈ xs, parts.Meets test (spec v a)
  have check (xs : List A) : (!(viable xs).isEmpty) = true ↔ P xs := by
    rw [Bool.not_eq_true',List.isEmpty_eq_false_iff]
    constructor
    · intro h
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨v,(parts.mem_candidates test variants spec xs v).mp hv⟩
    · rintro ⟨v,h⟩
      exact List.ne_nil_of_mem ((parts.mem_candidates test variants spec xs v).mpr h)
  unfold matchVariants
  dsimp only
  by_cases clean : parts.issues = []
  case neg =>
    simp [clean]
  rw [ite_eq_right (by simp [clean])]
  by_cases nonempty : variants = []
  · rw [ite_eq_left (by simp [nonempty])]
    exact ⟨clean,nonempty⟩
  rw [ite_eq_right (by simpa using nonempty)]
  by_cases empty : viable items = []
  · rw [ite_eq_left (List.isEmpty_iff.mpr empty)]
    have bad : ¬ P items := by rw [← check]; simp [empty]
    have minimal := Assignment.isolate_spec _ P check (by
      rintro xs ys sub ⟨v,h,all⟩
      exact ⟨v,h,fun a mem => all a (sub.subset mem)⟩) items bad
    obtain ⟨sub,fail,smaller⟩ := minimal
    refine ⟨clean,sub,?_,fail,smaller⟩
    intro nil
    apply fail
    unfold P
    rw [nil]
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨v,hv,by simp⟩
  · rw [ite_eq_right (fun h => empty (List.isEmpty_iff.mp h))]
    exact ⟨clean,empty,List.filter_sublist ..,parts.mem_candidates test variants spec items⟩

/-- One charge per unmet preference, even when several checks fail at its path. -/
structure VariantReport (I S R V A : Type) where
  variant : V
  misses : List (A × List (MountIssue I S R))
  cost : Nat
  deriving Repr, DecidableEq

variable (required preferred : List A) (price : V → A → Nat)

/-- Score one candidate on an already validated assembly. -/
def variantReport (v : V) : VariantReport I S R V A :=
  let misses := preferred.filterMap fun a =>
    let s := spec v a
    let failures := parts.checkMount test s
    if failures.isEmpty then none
    else some (a,failures.map (.atPath s.root s.path ·))
  ⟨v,misses,(misses.map fun row => price v row.1).sum⟩

private theorem variantReport_misses (v : V) :
    (parts.variantReport test spec preferred price v).misses.map Prod.fst =
      preferred.filter fun a => !(parts.checkMount test (spec v a)).isEmpty := by
  induction preferred with
  | nil => rfl
  | cons a as ih =>
    unfold variantReport at *
    simp only [List.filterMap_cons,List.filter_cons]
    by_cases h : parts.checkMount test (spec v a) = [] <;> simp [h] at ih ⊢ <;> exact ih

theorem variantReport_miss_iff (v : V) (a : A) :
    a ∈ (parts.variantReport test spec preferred price v).misses.map Prod.fst ↔
      a ∈ preferred ∧ ¬ parts.Meets test (spec v a) := by
  rw [variantReport_misses]
  simp [checkMount_iff]

theorem variantReport_issues (v : V) (clean : parts.issues = []) :
    (parts.variantReport test spec preferred price v).misses.flatMap Prod.snd =
      parts.audit test (preferred.map (spec v)) := by
  induction preferred with
  | nil => simp [variantReport,audit,clean]
  | cons a as ih =>
    by_cases h : parts.checkMount test (spec v a) = [] <;>
      simp [variantReport,audit,clean,h] at ih ⊢ <;> simp [ih]

theorem variantReport_cost (v : V) (clean : parts.issues = []) :
    (parts.variantReport test spec preferred price v).cost =
      ((preferred.filter fun a => !(parts.audit test [spec v a]).isEmpty).map (price v)).sum := by
  have same := parts.variantReport_misses test spec preferred price v
  have keys : (parts.variantReport test spec preferred price v).misses.map Prod.fst =
      preferred.filter fun a => !(parts.audit test [spec v a]).isEmpty := by
    rw [same]
    simp [audit,clean]
  rw [← keys,List.map_map]
  rfl

/-- Keep every least-cost variant satisfying the required mounts. Diagnose
conflicts using only the required mounts, before pricing any preferences. -/
def preferVariants : VariantMatch I S (VariantReport I S R V A) A :=
  match parts.matchVariants test variants spec required with
  | .invalid errors => .invalid errors
  | .noVariants => .noVariants
  | .conflict core => .conflict core
  | .matches hits =>
    let rows := hits.map (parts.variantReport test spec preferred price)
    let best := (rows.map VariantReport.cost).min?
    .matches (rows.filter fun row => some row.cost == best)

theorem preferVariants_spec :
    let report := parts.variantReport test spec preferred price
    let eligible := fun v => v ∈ variants ∧ ∀ a ∈ required, parts.Meets test (spec v a)
    match parts.preferVariants test variants spec required preferred price with
    | .invalid errors => parts.matchVariants test variants spec required = .invalid errors
    | .noVariants => parts.matchVariants test variants spec required = .noVariants
    | .conflict core => parts.matchVariants test variants spec required = .conflict core
    | .matches rows => parts.issues = [] ∧ rows ≠ [] ∧
        rows.Sublist (variants.map report) ∧
        ∀ row, row ∈ rows ↔ row = report row.variant ∧ eligible row.variant ∧
          ∀ v, eligible v → row.cost ≤ (report v).cost := by
  have h := parts.matchVariants_spec test variants spec required
  unfold preferVariants
  cases eq : parts.matchVariants test variants spec required with
  | invalid | noVariants | conflict => rfl
  | «matches» hits =>
    rw [eq] at h
    obtain ⟨clean,nonempty,sub,mem⟩ := h
    let report := parts.variantReport test spec preferred price
    let rows := hits.map report
    have someMin : (rows.map VariantReport.cost).min? ≠ none := by
      simp [rows,nonempty]
    obtain ⟨n,hn⟩ := Option.ne_none_iff_exists'.mp someMin
    obtain ⟨found,least⟩ := List.min?_eq_some_iff.mp hn
    obtain ⟨winner,win,cost⟩ := List.mem_map.mp found
    refine ⟨clean,?_,(List.filter_sublist ..).trans (sub.map report),?_⟩
    · apply List.ne_nil_of_mem (a := winner)
      exact List.mem_filter.mpr ⟨win,beq_iff_eq.mpr (by rw [cost]; exact hn.symm)⟩
    · intro row
      rw [List.mem_filter,beq_iff_eq]
      constructor
      · rintro ⟨inRows,best⟩
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inRows
        refine ⟨rfl,(mem x).mp hx,?_⟩
        intro y hy
        have same := Option.some.inj (best.trans hn)
        rw [same]
        exact least _ (List.mem_map.mpr ⟨report y,List.mem_map_of_mem ((mem y).mpr hy),rfl⟩)
      · rintro ⟨same,valid,low⟩
        have member : row ∈ rows := List.mem_map.mpr ⟨_,(mem _).mpr valid,same.symm⟩
        refine ⟨member,?_⟩
        obtain ⟨x,hx,hwin⟩ := List.mem_map.mp win
        have top := low x ((mem x).mp hx)
        change row.cost ≤ (report x).cost at top
        rw [hwin,cost] at top
        have equal := Nat.le_antisymm top (least _ (List.mem_map_of_mem member))
        rw [equal]
        exact hn.symm

end Assembly
end Gamelib
