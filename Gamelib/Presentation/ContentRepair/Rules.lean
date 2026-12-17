import Gamelib.Presentation.Assembly.Audit

namespace Gamelib

/-- An exception to one rule at one path, tied to the expected asset ID. -/
structure MountWaiver (I S R : Type) where
  id : I
  target : MountPath I S
  rule : R
  deriving DecidableEq, Repr

def MountWaiver.rejection {I S R : Type} (w : MountWaiver I S R) : MountIssue I S R :=
  .atPath w.target.root w.target.path (.rejected w.id w.rule)

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (specs : List (MountSpec I S R))

/-- Pair each resolved asset with its specification in input order.
Unresolved paths are omitted. Use `audit` to report them. -/
def resolvedSpecs :=
  specs.filterMap fun s => (parts.resolve s.root s.path).map fun a => (a,s)

/-- Collect rules for a shared ID from previously resolved specifications. -/
def rulesForAsset (rows : List (Asset I D × MountSpec I S R)) (id : I) :=
  rows.flatMap fun (a,s) =>
    if a.id = id then s.rules.map fun r => (MountPath.mk s.root s.path,r) else []

/-- All rules on paths resolving to this ID, in specification order. -/
def contentRules (id : I) := rulesForAsset (parts.resolvedSpecs specs) id

theorem mem_resolvedSpecs (a : Asset I D) (s : MountSpec I S R) :
    (a,s) ∈ parts.resolvedSpecs specs ↔ s ∈ specs ∧ parts.resolve s.root s.path = some a := by
  simp [resolvedSpecs,List.mem_filterMap]
  grind

theorem mem_contentRules (id : I) (target : MountPath I S) (rule : R) :
    (target,rule) ∈ parts.contentRules specs id ↔
      (∃ a, parts.resolve target.root target.path = some a ∧ a.id = id) ∧
      ∃ s ∈ specs, s.root = target.root ∧ s.path = target.path ∧ rule ∈ s.rules := by
  constructor
  · intro mem
    obtain ⟨⟨a,s⟩,m,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨ms,found⟩ := (parts.mem_resolvedSpecs specs a s).mp m
    dsimp only at hit
    split at hit
    case isFalse => contradiction
    rename_i same
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp hit
    obtain ⟨path,rule⟩ := Prod.mk.inj eq
    rw [← path,← rule]
    exact ⟨⟨a,found,same⟩,s,ms,rfl,rfl,mr⟩
  · rintro ⟨⟨a,found,same⟩,s,ms,root,path,rule⟩
    refine List.mem_flatMap.mpr ⟨(a,s),(parts.mem_resolvedSpecs specs a s).mpr
      ⟨ms,by rwa [root,path]⟩,?_⟩
    simp [same,root,path,rule]

/-- Gather the rules for one shared asset in specification order, including duplicates.
Skip unresolved paths. Use `audit` to check those paths and slot allowlists. -/
def sharedRules (id : I) : List R :=
  (parts.contentRules specs id).map Prod.snd

theorem mem_sharedRules (id : I) (r : R) :
    r ∈ parts.sharedRules specs id ↔
      ∃ s ∈ specs, ∃ a, parts.resolve s.root s.path = some a ∧ a.id = id ∧ r ∈ s.rules := by
  rw [sharedRules,List.mem_map]
  constructor
  · rintro ⟨⟨target,rule⟩,mem,rfl⟩
    obtain ⟨⟨a,hit,same⟩,s,ms,root,path,mr⟩ := (parts.mem_contentRules specs id target rule).mp mem
    exact ⟨s,ms,a,by rwa [root,path],same,mr⟩
  · rintro ⟨s,ms,a,hit,same,mr⟩
    exact ⟨(⟨s.root,s.path⟩,r),(parts.mem_contentRules specs id _ _).mpr
      ⟨⟨a,hit,same⟩,s,ms,rfl,rfl,mr⟩,rfl⟩

theorem resolve_of_mem_resolvedSpecs {row : Asset I D × MountSpec I S R} (mem : row ∈ parts.resolvedSpecs specs) :
    parts.resolve row.1.id [] = some row.1 := by
  obtain ⟨s,_,h⟩ := List.mem_filterMap.mp mem
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  simpa using (parts.resolve_append ha []).symm.trans (by simpa using ha)

variable [DecidableEq R] (waivers : List (MountWaiver I S R))

/-- Keep a rule unless an exception matches its root, path, asset ID and rule. -/
def requiresMountRule (root : I) (path : List S) (id : I) (r : R) :=
  !waivers.contains ⟨id,⟨root,path⟩,r⟩

end Assembly
end Gamelib
