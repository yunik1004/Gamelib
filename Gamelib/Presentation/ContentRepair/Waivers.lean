import Gamelib.Core.Foundation.Lists
import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.ContentRepair.Rules

namespace Gamelib

/-- Exceptions grouped by their effect on the current assembly. -/
structure WaiverReview (I S R : Type) where
  active : List (MountWaiver I S R)
  satisfied : List (MountWaiver I S R)
  stale : List (MountWaiver I S R)
  deriving Repr, DecidableEq

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S] [DecidableEq R]
  (parts : Assembly I S D) (test : R → Asset I D → Bool)
  (specs : List (MountSpec I S R))
  (waivers : List (MountWaiver I S R))

/-- Check all requirements except explicitly waived rejections at matching IDs. -/
def auditWithWaivers :=
  (parts.audit test specs).filter fun issue => match issue with
    | .atPath root path (.rejected i r) => requiresMountRule waivers root path i r
    | _ => true

theorem mem_auditWithWaivers (issue : MountIssue I S R) :
    issue ∈ parts.auditWithWaivers test specs waivers ↔ issue ∈ parts.audit test specs ∧
      match issue with
      | .atPath root path (.rejected i r) => ⟨i,⟨root,path⟩,r⟩ ∉ waivers
      | _ => True := by
  cases issue with
  | invalid => simp [auditWithWaivers]
  | atPath root path failure => cases failure <;> simp [auditWithWaivers,requiresMountRule]

/-- Exceptions whose path no longer resolves to the intended asset or whose
rule no longer occurs there. Inspect structural errors with auditWithWaivers. -/
def staleWaivers :=
  let rows := parts.resolvedSpecs specs
  waivers.filter fun w => !(rulesForAsset rows w.id).contains (w.target,w.rule)

theorem mem_staleWaivers (w : MountWaiver I S R) :
    w ∈ parts.staleWaivers specs waivers ↔ w ∈ waivers ∧
      (w.target,w.rule) ∉ parts.contentRules specs w.id := by
  simp [staleWaivers,contentRules]

theorem waiver_current {w : MountWaiver I S R} (listed : w ∈ waivers) :
    w ∉ parts.staleWaivers specs waivers ↔
      (∃ a, parts.resolve w.target.root w.target.path = some a ∧ a.id = w.id) ∧
      ∃ s ∈ specs, s.root = w.target.root ∧ s.path = w.target.path ∧ w.rule ∈ s.rules := by
  simp [mem_staleWaivers,listed]
  exact parts.mem_contentRules specs w.id w.target w.rule

/-- Structural, path and slot errors prevent a reliable exception review. -/
def blocksReview : MountIssue I S R → Bool
  | .atPath _ _ (.rejected _ _) => false
  | _ => true

/-- Review a pre-deduplicated exception list when checking many assemblies. -/
def reviewDistinctWaivers (_unique : waivers.Nodup) : Except (List (MountIssue I S R)) (WaiverReview I S R) :=
  let issues := parts.audit test specs
  match issues.filter blocksReview with
  | [] =>
    let stale := parts.staleWaivers specs waivers
    let active := waivers.filter fun w => issues.contains w.rejection
    let satisfied := waivers.filter fun w =>
      !active.contains w && !stale.contains w
    .ok ⟨active,satisfied,stale⟩
  | errors => .error errors

/-- Classify each distinct exception once. Refuse to recommend removals when
the structure, path resolution or allowed slot checks fail. -/
def reviewWaivers :=
  parts.reviewDistinctWaivers test specs waivers.eraseDups (eraseDups_nodup _)

theorem reviewWaivers_spec {report : WaiverReview I S R}
    (ok : parts.reviewWaivers test specs waivers = .ok report) :
    parts.issues = [] ∧ report.active.Nodup ∧ report.satisfied.Nodup ∧ report.stale.Nodup ∧
    ∀ w, (w ∈ report.active ↔ w ∈ waivers ∧ w.rejection ∈ parts.audit test specs) ∧
      (w ∈ report.satisfied ↔ w ∈ waivers ∧ w ∉ report.active ∧ w ∉ report.stale) ∧
      (w ∈ report.stale ↔ w ∈ parts.staleWaivers specs waivers) := by
  unfold reviewWaivers reviewDistinctWaivers at ok
  dsimp only at ok
  split at ok
  case h_2 => contradiction
  rename_i clean
  cases ok
  have unique := eraseDups_nodup waivers
  refine ⟨?_,unique.filter _,unique.filter _,unique.filter _,?_⟩
  · cases h : parts.issues with
    | nil => rfl
    | cons => simp [audit,h,blocksReview] at clean
  · intro w
    simp [List.mem_eraseDups,staleWaivers]
    grind

theorem reviewWaivers_active {report : WaiverReview I S R}
    (ok : parts.reviewWaivers test specs waivers = .ok report) (w : MountWaiver I S R) :
    w ∈ report.active ↔ w ∈ waivers ∧ w ∉ parts.staleWaivers specs waivers ∧
      ∃ a, parts.resolve w.target.root w.target.path = some a ∧ ¬test w.rule a := by
  obtain ⟨valid,_,_,_,all⟩ := parts.reviewWaivers_spec test specs waivers ok
  rw [(all w).1,MountWaiver.rejection,mem_rejected]
  constructor
  · rintro ⟨listed,_,declared,a,found,eq,bad⟩
    exact ⟨listed,(parts.waiver_current specs waivers listed).mpr
      ⟨⟨a,found,eq⟩,declared⟩,a,found,bad⟩
  · rintro ⟨listed,current,a,found,bad⟩
    obtain ⟨⟨b,h,eq⟩,declared⟩ := (parts.waiver_current specs waivers listed).mp current
    rw [found] at h
    cases h
    exact ⟨listed,valid,declared,a,found,eq,bad⟩

theorem reviewWaivers_satisfied {report : WaiverReview I S R}
    (ok : parts.reviewWaivers test specs waivers = .ok report) (w : MountWaiver I S R) :
    w ∈ report.satisfied ↔ w ∈ waivers ∧ w ∉ parts.staleWaivers specs waivers ∧
      ∃ a, parts.resolve w.target.root w.target.path = some a ∧ test w.rule a := by
  obtain ⟨valid,_,_,_,all⟩ := parts.reviewWaivers_spec test specs waivers ok
  obtain ⟨active,satisfied,stale⟩ := all w
  rw [satisfied,stale,active,MountWaiver.rejection,mem_rejected]
  constructor
  · rintro ⟨listed,unused,current⟩
    obtain ⟨⟨a,found,eq⟩,declared⟩ := (parts.waiver_current specs waivers listed).mp current
    refine ⟨listed,current,a,found,?_⟩
    exact Classical.byContradiction fun bad =>
      unused ⟨listed,valid,declared,a,found,eq,bad⟩
  · rintro ⟨listed,current,a,found,pass⟩
    refine ⟨listed,?_,current⟩
    rintro ⟨_,_,_,b,h,_,fail⟩
    rw [found] at h
    cases h
    exact fail pass

/-- Preserving the current audit requires exactly the same exceptions on
actual rejections, regardless of duplicates and exceptions to passing rules. -/
theorem auditWithWaivers_eq_iff (other : List (MountWaiver I S R)) :
    parts.auditWithWaivers test specs waivers = parts.auditWithWaivers test specs other ↔
      ∀ w : MountWaiver I S R, w.rejection ∈ parts.audit test specs →
        (w ∈ waivers ↔ w ∈ other) := by
  constructor
  · intro same w mem
    have eq := parts.mem_auditWithWaivers test specs waivers w.rejection
    rw [same,mem_auditWithWaivers] at eq
    unfold MountWaiver.rejection at mem
    simp only [mem,true_and,MountWaiver.rejection] at eq
    change (w ∉ other ↔ w ∉ waivers) at eq
    grind
  · intro same
    apply List.filter_congr
    intro issue mem
    cases issue with
    | invalid => rfl
    | atPath root path failure =>
      cases failure with
      | rejected i r =>
        have eq := same ⟨i,⟨root,path⟩,r⟩ mem
        simp [requiresMountRule,eq]
      | _ => rfl

/-- The active list preserves the complete ordered report and is contained
in every exception list producing that same report for this assembly. -/
theorem reviewWaivers_minimum {report : WaiverReview I S R}
    (ok : parts.reviewWaivers test specs waivers = .ok report) :
    parts.auditWithWaivers test specs waivers = parts.auditWithWaivers test specs report.active ∧
    ∀ other, parts.auditWithWaivers test specs waivers = parts.auditWithWaivers test specs other →
      report.active ⊆ other := by
  obtain ⟨_,_,_,_,all⟩ := parts.reviewWaivers_spec test specs waivers ok
  constructor
  · apply (parts.auditWithWaivers_eq_iff test specs waivers _).mpr
    intro w mem
    simp only [(all w).1,mem,and_true]
  · intro other same w mem
    obtain ⟨listed,hit⟩ := (all w).1.mp mem
    exact ((parts.auditWithWaivers_eq_iff test specs waivers other).mp same w hit).mp listed

end Assembly
end Gamelib
