import Gamelib.Core.Pareto
import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.ContentRepair.Rules

namespace Gamelib.Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (test : R → Asset I D → Bool)
  (options : I → D → List D) (specs : List (MountSpec I S R))

/-- A proposed payload and all path-specific rules that it would violate. -/
structure ContentAlternative (I S D R : Type) where
  value : D
  rejected : List (MountPath I S × R)
  deriving DecidableEq, Repr

private def evaluateContent (a : Asset I D) (rules : List (MountPath I S × R)) (d : D) :
    ContentAlternative I S D R :=
  ⟨d,rules.filter fun r => !test r.2 {a with content := d}⟩

variable [DecidableEq R]

private def noMore (x y : ContentAlternative I S D R) :=
  decide (x.rejected ⊆ y.rejected)

/-- Compare the original and listed payloads on all paths to one asset. Keep
one representative per inclusion-minimal set of rejected rules. Prefer the
original, then earlier options, when the rejected sets agree. -/
def contentAlternatives (id : I) :
    Except (List (MountIssue I S R)) (List (ContentAlternative I S D R)) :=
  match parts.audit (fun _ _ => true) specs with
  | [] =>
    match parts.resolve id [] with
    | none => .error [.atPath id [] (.missingPart id)]
    | some a =>
      let rules := parts.contentRules specs id
      let rows := (a.content :: options id a.content).map (evaluateContent test a rules)
      .ok (Pareto.frontier noMore rows.reverse).reverse
  | errors => .error errors

/-- Every row states exactly which rules fail. Every supplied choice has a
representative failing a subset of its rules, and no two rows subsume each other. -/
theorem contentAlternatives_spec {id : I} {rows : List (ContentAlternative I S D R)}
    (ok : parts.contentAlternatives test options specs id = .ok rows) :
    ∃ a, parts.resolve id [] = some a ∧
      (∀ row ∈ rows, row.value ∈ a.content :: options id a.content ∧
        row.rejected = (parts.contentRules specs id).filter
          (fun r => !test r.2 {a with content := row.value})) ∧
      (∀ d ∈ a.content :: options id a.content, ∃ row ∈ rows,
        ∀ r ∈ row.rejected, ¬test r.2 {a with content := d}) ∧
      ∀ x ∈ rows, ∀ y ∈ rows, x.rejected ⊆ y.rejected → x = y := by
  unfold contentAlternatives at ok
  split at ok
  case h_2 => contradiction
  split at ok
  case h_1 => contradiction
  rename_i a found
  cases ok
  let inputs := a.content :: options id a.content
  let ratings := inputs.map (evaluateContent test a (parts.contentRules specs id))
  refine ⟨a,found,?_,?_,?_⟩
  · intro row mem
    have h := Pareto.subset noMore ratings.reverse (List.mem_reverse.mp mem)
    obtain ⟨d,m,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    exact ⟨m,rfl⟩
  · intro d m
    have h : evaluateContent test a (parts.contentRules specs id) d ∈ ratings :=
      List.mem_map_of_mem m
    obtain ⟨row,mem,le⟩ := Pareto.covers noMore
      (fun _ => decide_eq_true (List.Subset.refl _))
      (fun x y => decide_eq_true (List.Subset.trans (of_decide_eq_true x) (of_decide_eq_true y)))
      ratings.reverse _ (List.mem_reverse.mpr h)
    refine ⟨row,List.mem_reverse.mpr mem,?_⟩
    intro r hr
    have sub := of_decide_eq_true le
    simpa using (List.mem_filter.mp (sub hr)).2
  · intro x hx y hy sub
    exact Pareto.eq_of_better noMore (List.mem_reverse.mp hx) (List.mem_reverse.mp hy)
      (decide_eq_true sub)

private theorem alternatives_cover {id : I} {rows : List (ContentAlternative I S D R)}
    (ok : parts.contentAlternatives test options specs id = .ok rows)
    {a : Asset I D} (found : parts.resolve id [] = some a)
    (waived : MountPath I S × R → Prop) :
    (∃ row ∈ rows, ∀ r ∈ row.rejected, waived r) ↔
      ∃ d ∈ a.content :: options id a.content, ∀ r ∈ parts.contentRules specs id,
        ¬ waived r → test r.2 {a with content := d} := by
  obtain ⟨other,h,exactRows,covers,_⟩ := parts.contentAlternatives_spec test options specs ok
  rw [found] at h
  cases h
  constructor
  · rintro ⟨row,m,sub⟩
    obtain ⟨choice,eq⟩ := exactRows row m
    refine ⟨row.value,choice,?_⟩
    intro r mem required
    rw [eq] at sub
    apply Classical.byContradiction
    intro bad
    exact required (sub r (List.mem_filter.mpr ⟨mem,by simp [bad]⟩))
  · rintro ⟨d,m,pass⟩
    obtain ⟨row,mem,rejected⟩ := covers d m
    refine ⟨row,mem,?_⟩
    intro r hr
    have all := (exactRows row mem).2
    have listed : r ∈ parts.contentRules specs id := by
      rw [all] at hr
      exact (List.mem_filter.mp hr).1
    exact Classical.byContradiction fun h => rejected r hr (pass r listed h)

/-- A proposed set of exceptions suffices for this asset exactly when it
contains every rejection of at least one returned row. -/
theorem contentAlternatives_waive {id : I} {rows : List (ContentAlternative I S D R)}
    (ok : parts.contentAlternatives test options specs id = .ok rows)
    {a : Asset I D} (found : parts.resolve id [] = some a)
    (waived : List (MountPath I S × R)) :
    (∃ row ∈ rows, row.rejected ⊆ waived) ↔
      ∃ d ∈ a.content :: options id a.content, ∀ r ∈ parts.contentRules specs id,
        r ∉ waived → test r.2 {a with content := d} := by
  exact parts.alternatives_cover test options specs ok found (· ∈ waived)

/-- Proposed exceptions for a row from contentAlternatives on the given ID. -/
def ContentAlternative.proposedWaivers (row : ContentAlternative I S D R) (id : I) :=
  row.rejected.map fun (path,r) => MountWaiver.mk id path r

/-- Check whether the supplied exceptions cover every rejection of this row.
Use the same asset ID as in `contentAlternatives`. -/
def ContentAlternative.coveredBy (row : ContentAlternative I S D R) (id : I)
    (waivers : List (MountWaiver I S R)) :=
  row.rejected.all fun r => waivers.contains ⟨id,r.1,r.2⟩

theorem ContentAlternative.coveredBy_iff (row : ContentAlternative I S D R) (id : I)
    (waivers : List (MountWaiver I S R)) :
    row.coveredBy id waivers ↔ row.proposedWaivers id ⊆ waivers := by
  simp [coveredBy,proposedWaivers,List.all_eq_true,List.subset_def]
  grind

/-- The returned rows suffice to decide whether this asset has a permitted
payload under the full exception list, including exceptions for other IDs. -/
theorem contentAlternatives_withWaivers {id : I} {rows : List (ContentAlternative I S D R)}
    (ok : parts.contentAlternatives test options specs id = .ok rows)
    {a : Asset I D} (found : parts.resolve id [] = some a)
    (waivers : List (MountWaiver I S R)) :
    rows.any (fun row => row.coveredBy id waivers) ↔
      ∃ d ∈ a.content :: options id a.content, ∀ r ∈ parts.contentRules specs id,
        requiresMountRule waivers r.1.root r.1.path id r.2 → test r.2 {a with content := d} := by
  simpa [List.any_eq_true,ContentAlternative.coveredBy,List.all_eq_true,requiresMountRule] using
      parts.alternatives_cover test options specs ok found
        (fun r => MountWaiver.mk id r.1 r.2 ∈ waivers)

end Gamelib.Assembly
