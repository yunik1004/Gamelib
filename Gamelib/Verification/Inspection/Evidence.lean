import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.CheckTable
import Gamelib.Presentation.Assembly.Index
import Gamelib.Verification.Inspection

/-! Bind supplied measurements to an asset revision before checking them.
The caller supplies both the revision identifiers and the measurements. -/

namespace Gamelib

/-- One measurement record for a specific revision of an asset. -/
structure AssetEvidence (I V F : Type) where
  id : I
  revision : V
  facts : F
  deriving Repr, DecidableEq

namespace AssetEvidence
variable {I V F : Type} [DecidableEq I] [DecidableEq V]
  (rows : List (AssetEvidence I V F)) (id : I) (revision : V)

/-- Keep every exact match, including duplicates, in input order. -/
def matching := rows.filter fun row => row.id == id && row.revision == revision

theorem mem_matching (row : AssetEvidence I V F) :
    row ∈ matching rows id revision ↔ row ∈ rows ∧ row.id = id ∧ row.revision = revision := by
  simp [matching]

end AssetEvidence

namespace Inspection

/-- A stale record has the right asset ID but no matching revision. Failed
checks carry zero-based rule indices and messages, including duplicates. -/
inductive EvidenceIssue (I V : Type) where
  | missing (id : I) (revision : V)
  | stale (id : I) (revision : V) (available : List V)
  | ambiguous (id : I) (revision : V) (count : Nat)
  | failed (id : I) (revision : V) (errors : List (Nat × String))
  deriving Repr, DecidableEq

variable {I V F : Type} (rules : Inspection F)

/-- Keep rule positions even when several failed checks share a message. -/
def indexedErrors (facts : F) :=
  (Check.tableFailures rules [facts]).map fun f => (f.rule,f.message)

theorem indexedErrors_map (facts : F) :
    (rules.indexedErrors facts).map Prod.snd = rules.errors facts := by
  simpa [indexedErrors,List.map_map,Function.comp_def,errors] using
    Check.tableFailures_messages rules [facts]

theorem mem_indexedErrors (facts : F) (i : Nat) (message : String) :
    (i,message) ∈ rules.indexedErrors facts ↔
      ∃ r, rules[i]? = some r ∧ r.test facts = false ∧ message = r.message := by
  simp only [indexedErrors,List.mem_map,Check.mem_tableFailures_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨f,⟨x,r,h,atRule,bad,txt⟩,rfl,rfl⟩
    have := List.mem_of_getElem? h
    simp only [List.mem_singleton] at this
    subst x
    exact ⟨r,atRule,bad,txt⟩
  · rintro ⟨r,atRule,bad,txt⟩
    exact ⟨⟨0,i,message⟩,⟨facts,r,rfl,atRule,bad,txt⟩,rfl,rfl⟩

end Inspection

namespace AssetEvidence

private inductive Match (F : Type) where
  | absent
  | unique (facts : F)
  | duplicate (count : Nat)

private def summarize {I V F : Type} : List (AssetEvidence I V F) → Match F
  | [] => .absent
  | [row] => .unique row.facts
  | _ :: _ :: rest => .duplicate (rest.length + 2)

/-- Prepared evidence for repeated checks. Each exact key stores either one
measurement or the number of ambiguous rows. Revision histories retain duplicates. -/
structure Index (I V F : Type) where
  private mk ::
  private lookup : I → V → Match F
  private revisions : I → List V

variable {I V F : Type} (idx : Index I V F) (rules : Inspection F) (id : I) (revision : V)

private def Index.measure : Except (Inspection.EvidenceIssue I V) F :=
  match idx.lookup id revision with
  | .absent =>
    let available := idx.revisions id
    .error (if available.isEmpty then .missing id revision
      else .stale id revision available)
  | .unique facts => .ok facts
  | .duplicate count => .error (.ambiguous id revision count)

/-- Reuse the lookup tables across different rule sets. Only a unique match runs checks. -/
def Index.evidenceIssue? : Option (Inspection.EvidenceIssue I V) :=
  match idx.measure id revision with
  | .error issue => some issue
  | .ok facts =>
    let errors := rules.indexedErrors facts
    if errors.isEmpty then none else some (.failed id revision errors)

variable [DecidableEq I] [DecidableEq V] (rows : List (AssetEvidence I V F))

private def linearIndex : Index I V F :=
  ⟨fun i v => summarize (matching rows i v),
   fun i => (rows.filter (·.id == i)).map AssetEvidence.revision⟩

variable [Hashable I] [Hashable V]

-- Keep one set of facts only while the exact key is unique. For a repeated
-- key, counting further rows avoids retaining a list of discarded measurements.
private def addMatch (facts : F) : Match F → Match F
  | .absent => .unique facts
  | .unique _ => .duplicate 2
  | .duplicate n => .duplicate (n+1)

private def summarizeByKey : Std.HashMap (I × V) (Match F) :=
  rows.foldr (fun row acc => acc.alter (row.id,row.revision)
    (fun prev => some (addMatch row.facts (prev.getD .absent)))) ∅

private theorem summarizeByKey_lookup (i : I) (v : V) :
    (summarizeByKey rows).getD (i,v) .absent = summarize (matching rows i v) := by
  induction rows with
  | nil => simp [summarizeByKey,matching,summarize]
  | cons r rs ih =>
    simp only [summarizeByKey,List.foldr_cons,Std.HashMap.getD_eq_getD_getElem?,
      Std.HashMap.getElem?_alter,matching,List.filter_cons] at ih ⊢
    by_cases hit : r.id = i ∧ r.revision = v
    · simp [hit.1,hit.2,ih]
      generalize rs.filter (fun row => row.id == i && row.revision == v) = tail
      rcases tail with _ | ⟨_,_ | ⟨_,_⟩⟩ <;> rfl
    · simp [hit,ih]

/-- Build one table by ID and another by ID and revision. Rebuild when the
evidence changes. The measured facts need neither hashing nor equality. -/
def index : Index I V F :=
  let history := groupValuesByKey AssetEvidence.id AssetEvidence.revision rows
  let summary := summarizeByKey rows
  ⟨fun i v => summary.getD (i,v) .absent,fun i => history.getD i []⟩

private theorem index_eq_linearIndex : index rows = linearIndex rows := by
  unfold index linearIndex
  dsimp only
  congr 1
  · funext i v
    exact summarizeByKey_lookup rows i v
  · funext i
    exact groupValuesByKey_lookup AssetEvidence.id AssetEvidence.revision rows i

end AssetEvidence

namespace Inspection
variable {I V F : Type} (rules : Inspection F)
variable [DecidableEq I] [DecidableEq V]
  (rows : List (AssetEvidence I V F)) (id : I) (revision : V)

/-- Require exactly one record with the requested ID and revision, even for
an empty inspection. Other revisions may coexist. If none matches, list the
available revisions in input order. Revision equality does not imply recency. -/
def evidenceIssue? : Option (EvidenceIssue I V) :=
  (AssetEvidence.linearIndex rows).evidenceIssue? rules id revision

theorem evidenceIssue?_eq_none_iff :
    rules.evidenceIssue? rows id revision = none ↔
      ∃ row, AssetEvidence.matching rows id revision = [row] ∧
        ∀ r ∈ rules, r.test row.facts := by
  have clear (f : F) : (rules.indexedErrors f).isEmpty ↔ ∀ r ∈ rules, r.test f := by
    rw [List.isEmpty_iff,← List.map_eq_nil_iff (f := Prod.snd),indexedErrors_map,passed]
  unfold evidenceIssue? AssetEvidence.Index.evidenceIssue? AssetEvidence.Index.measure
    AssetEvidence.linearIndex
  dsimp only
  generalize AssetEvidence.matching rows id revision = xs
  rcases xs with _ | ⟨row,_ | ⟨_,rest⟩⟩ <;> simp only [AssetEvidence.summarize]
  · simp
  · simp only [List.cons.injEq,clear]; simp [← clear]
  · simp

theorem evidenceIssue?_missing_iff :
    rules.evidenceIssue? rows id revision = some (.missing id revision) ↔
      ∀ row ∈ rows, row.id ≠ id := by
  have empty (absent : ∀ row ∈ rows, row.id ≠ id) :
      AssetEvidence.matching rows id revision = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp only [AssetEvidence.mem_matching]
    grind
  unfold evidenceIssue? AssetEvidence.Index.evidenceIssue? AssetEvidence.Index.measure
    AssetEvidence.linearIndex
  dsimp only
  cases h : AssetEvidence.matching rows id revision with
  | nil => simp [AssetEvidence.summarize]
  | cons row rs => cases rs <;> simp [AssetEvidence.summarize] <;> grind

theorem evidenceIssue?_stale_iff (available : List V) :
    rules.evidenceIssue? rows id revision = some (.stale id revision available) ↔
      AssetEvidence.matching rows id revision = [] ∧
      (rows.filter (·.id == id)).map AssetEvidence.revision = available ∧ available ≠ [] := by
  unfold evidenceIssue? AssetEvidence.Index.evidenceIssue? AssetEvidence.Index.measure
    AssetEvidence.linearIndex
  dsimp only
  generalize AssetEvidence.matching rows id revision = xs
  rcases xs with _ | ⟨row,_ | ⟨_,rest⟩⟩ <;> simp only [AssetEvidence.summarize]
  · generalize (rows.filter (·.id == id)).map AssetEvidence.revision = vs
    cases vs <;> simp <;> grind
  · simp
  · simp

theorem evidenceIssue?_ambiguous_iff (count : Nat) :
    rules.evidenceIssue? rows id revision = some (.ambiguous id revision count) ↔
      (AssetEvidence.matching rows id revision).length = count ∧ 2 ≤ count := by
  unfold evidenceIssue? AssetEvidence.Index.evidenceIssue? AssetEvidence.Index.measure
    AssetEvidence.linearIndex
  dsimp only
  generalize AssetEvidence.matching rows id revision = xs
  rcases xs with _ | ⟨row,_ | ⟨_,rest⟩⟩ <;> simp only [AssetEvidence.summarize]
  · simp; split <;> simp <;> omega
  · simp <;> omega
  · simp; omega

theorem evidenceIssue?_failed_iff (errors : List (Nat × String)) :
    rules.evidenceIssue? rows id revision = some (.failed id revision errors) ↔
      ∃ row, AssetEvidence.matching rows id revision = [row] ∧
        rules.indexedErrors row.facts = errors ∧ errors ≠ [] := by
  unfold evidenceIssue? AssetEvidence.Index.evidenceIssue? AssetEvidence.Index.measure
    AssetEvidence.linearIndex
  dsimp only
  generalize AssetEvidence.matching rows id revision = xs
  rcases xs with _ | ⟨row,_ | ⟨_,rest⟩⟩ <;> simp only [AssetEvidence.summarize]
  · simp; split <;> simp
  · simp; grind
  · simp

end Inspection

@[simp] theorem AssetEvidence.index_evidenceIssue? {I V F : Type}
    [DecidableEq I] [DecidableEq V] [Hashable I] [Hashable V]
    (rows : List (AssetEvidence I V F)) (rules : Inspection F) (id : I) (revision : V) :
    (AssetEvidence.index rows).evidenceIssue? rules id revision =
      rules.evidenceIssue? rows id revision := by
  rw [AssetEvidence.index_eq_linearIndex]; rfl

/-- A broken path prevents inspection. Otherwise keep the exact mount
location alongside the evidence issue for the resolved asset. -/
inductive MountEvidenceIssue (I K V : Type) where
  | broken (location : MountPath I K) (reason : PathFailure I K)
  | evidence (location : MountPath I K) (issue : Inspection.EvidenceIssue I V)
  deriving Repr, DecidableEq

namespace Assembly

/-- Reuse the prepared attachment and measurement tables across mount paths.
Read the revision from the resolved asset, just as in the list check. -/
def Index.evidenceIssue? {I K D V F : Type} (parts : Index I K D)
    (location : MountPath I K) (revisionOf : Asset I D → V)
    (rules : Inspection F) (evidence : AssetEvidence.Index I V F) :
    Option (MountEvidenceIssue I K V) :=
  match parts.foldPath (fun _ _ => ()) () location.root location.path with
  | .error e => some (.broken location e)
  | .ok (_,p) =>
    (evidence.evidenceIssue? rules p.asset.id (revisionOf p.asset)).map (.evidence location)

variable {I K D V F : Type} [DecidableEq I] [DecidableEq K] [DecidableEq V]
  (parts : Assembly I K D) (location : MountPath I K) (revisionOf : Asset I D → V)
  (rules : Inspection F) (rows : List (AssetEvidence I V F))

/-- Check evidence for the actual mounted asset using first-match path lookup.
Audit duplicate declarations, cycles and unrelated links separately. -/
def evidenceIssue? : Option (MountEvidenceIssue I K V) :=
  parts.linearIndex.evidenceIssue? location revisionOf rules (AssetEvidence.linearIndex rows)

@[simp] theorem index_evidenceIssue? [Hashable I] [Hashable K] [Hashable V] :
    parts.index.evidenceIssue? location revisionOf rules (AssetEvidence.index rows) =
      parts.evidenceIssue? location revisionOf rules rows := by
  rw [index_eq_linearIndex,AssetEvidence.index_eq_linearIndex]; rfl

theorem evidenceIssue?_broken_iff (e : PathFailure I K) :
    parts.evidenceIssue? location revisionOf rules rows = some (.broken location e) ↔
      parts.inspectChain location.root location.path = .error e := by
  rw [parts.inspectChain_error_iff (fun _ _ => ()) (),foldPath]
  unfold evidenceIssue? Index.evidenceIssue?
  cases parts.linearIndex.foldPath (fun _ _ => ()) () location.root location.path <;>
    simp [Option.map_eq_some_iff]

theorem evidenceIssue?_resolved {asset : Asset I D}
    (hit : parts.resolve location.root location.path = some asset) :
    parts.evidenceIssue? location revisionOf rules rows =
      (rules.evidenceIssue? rows asset.id (revisionOf asset)).map (.evidence location) := by
  rw [← parts.foldPath_resolve (fun _ _ => ()) ()] at hit
  unfold evidenceIssue? Index.evidenceIssue?
  unfold foldPath at hit
  generalize parts.linearIndex.foldPath (fun _ _ => ()) () location.root location.path = result at hit ⊢
  cases result with
  | error => contradiction
  | ok result =>
    obtain ⟨_,p⟩ := result
    cases hit
    rfl

theorem evidenceIssue?_eq_none_iff :
    parts.evidenceIssue? location revisionOf rules rows = none ↔
      ∃ asset row, parts.resolve location.root location.path = some asset ∧
        AssetEvidence.matching rows asset.id (revisionOf asset) = [row] ∧
        ∀ r ∈ rules, r.test row.facts := by
  rw [← parts.foldPath_resolve (fun _ _ => ()) (),foldPath]
  unfold evidenceIssue? Index.evidenceIssue?
  cases parts.linearIndex.foldPath (fun _ _ => ()) () location.root location.path <;>
    simp [Except.toOption]
  exact Inspection.evidenceIssue?_eq_none_iff ..

end Assembly

/-- A source issue identifies which measurement could not be read. A comparison
failure records both mount paths, the resolved IDs and revisions, and every
failed rule with its zero-based index. -/
inductive PairEvidenceIssue (I K V : Type) where
  | left (issue : MountEvidenceIssue I K V)
  | right (issue : MountEvidenceIssue I K V)
  | failed (left right : MountPath I K) (leftKey rightKey : I × V)
      (errors : List (Nat × String))
  deriving Repr, DecidableEq

namespace Assembly
variable {I K D V F G : Type}

private def Index.readEvidence (parts : Index I K D) (location : MountPath I K)
    (revisionOf : Asset I D → V) (evidence : AssetEvidence.Index I V F) :
    Except (MountEvidenceIssue I K V) (AssetEvidence I V F) :=
  match parts.foldPath (fun _ _ => ()) () location.root location.path with
  | .error e => .error (.broken location e)
  | .ok (_,p) =>
    let id := p.asset.id
    let revision := revisionOf p.asset
    match evidence.measure id revision with
    | .error issue => .error (.evidence location issue)
    | .ok facts => .ok ⟨id,revision,facts⟩

/-- Compare measurements from two mounts using prepared indexes. Resolve the
left source first, then the right. Run the pair rules only after both succeed. -/
def Index.pairEvidenceIssue? (parts : Index I K D) (left right : MountPath I K)
    (revisionOf : Asset I D → V) (rules : Inspection (F × G))
    (a : AssetEvidence.Index I V F) (b : AssetEvidence.Index I V G) :
    Option (PairEvidenceIssue I K V) :=
  match parts.readEvidence left revisionOf a with
  | .error issue => some (.left issue)
  | .ok x =>
    match parts.readEvidence right revisionOf b with
    | .error issue => some (.right issue)
    | .ok y =>
      let errors := rules.indexedErrors (x.facts,y.facts)
      if errors.isEmpty then none
      else some (.failed left right (x.id,x.revision) (y.id,y.revision) errors)

variable [DecidableEq I] [DecidableEq K] [DecidableEq V] (parts : Assembly I K D)
    (left right : MountPath I K) (revisionOf : Asset I D → V) (rules : Inspection (F × G))
    (a : List (AssetEvidence I V F)) (b : List (AssetEvidence I V G))

/-- Compare two mounted assets using their own revisions and measurement types.
Even an empty rule list requires one exact report for each selected asset. -/
def pairEvidenceIssue? : Option (PairEvidenceIssue I K V) :=
  parts.linearIndex.pairEvidenceIssue? left right revisionOf rules
    (AssetEvidence.linearIndex a) (AssetEvidence.linearIndex b)

@[simp] theorem index_pairEvidenceIssue? [Hashable I] [Hashable K] [Hashable V] :
    parts.index.pairEvidenceIssue? left right revisionOf rules
        (AssetEvidence.index a) (AssetEvidence.index b) =
      parts.pairEvidenceIssue? left right revisionOf rules a b := by
  rw [index_eq_linearIndex,AssetEvidence.index_eq_linearIndex,AssetEvidence.index_eq_linearIndex]
  rfl

private theorem readEvidence_ok_iff (row : AssetEvidence I V F) :
    parts.linearIndex.readEvidence left revisionOf (AssetEvidence.linearIndex a) = .ok row ↔
      ∃ asset, parts.resolve left.root left.path = some asset ∧
        AssetEvidence.matching a asset.id (revisionOf asset) = [row] := by
  rw [← parts.foldPath_resolve (fun _ _ => ()) (),foldPath]
  unfold Index.readEvidence
  cases parts.linearIndex.foldPath (fun _ _ => ()) () left.root left.path with
  | error => simp [Except.toOption]
  | ok p =>
    obtain ⟨_,p⟩ := p
    simp only [Except.toOption,Option.map_some,Option.some.injEq,exists_eq_left']
    unfold AssetEvidence.Index.measure AssetEvidence.linearIndex
    dsimp only
    cases h : AssetEvidence.matching a p.asset.id (revisionOf p.asset) with
    | nil => simp [AssetEvidence.summarize]
    | cons x xs =>
      have mem := (AssetEvidence.mem_matching a p.asset.id (revisionOf p.asset) x).mp
        (by simp [h])
      cases xs with
      | nil =>
        obtain ⟨_,hi,hv⟩ := mem
        simp [AssetEvidence.summarize,← hi,← hv]
      | cons => simp [AssetEvidence.summarize]

/-- Passing requires both selected revisions to have exactly one report and
all pair checks to pass on those reports, in the supplied left-right order. -/
theorem pairEvidenceIssue?_eq_none_iff :
    parts.pairEvidenceIssue? left right revisionOf rules a b = none ↔
      ∃ x y u v, parts.resolve left.root left.path = some x ∧
        parts.resolve right.root right.path = some y ∧
        AssetEvidence.matching a x.id (revisionOf x) = [u] ∧
        AssetEvidence.matching b y.id (revisionOf y) = [v] ∧
        ∀ r ∈ rules, r.test (u.facts,v.facts) := by
  have clear (f : F × G) : (rules.indexedErrors f).isEmpty ↔ ∀ r ∈ rules, r.test f := by
    rw [List.isEmpty_iff,← List.map_eq_nil_iff (f := Prod.snd),Inspection.indexedErrors_map,
      Inspection.passed]
  have inputs : parts.pairEvidenceIssue? left right revisionOf rules a b = none ↔
      ∃ u v, parts.linearIndex.readEvidence left revisionOf (AssetEvidence.linearIndex a) = .ok u ∧
        parts.linearIndex.readEvidence right revisionOf (AssetEvidence.linearIndex b) = .ok v ∧
        ∀ r ∈ rules, r.test (u.facts,v.facts) := by
    unfold pairEvidenceIssue? Index.pairEvidenceIssue?
    cases parts.linearIndex.readEvidence left revisionOf (AssetEvidence.linearIndex a) <;>
      cases parts.linearIndex.readEvidence right revisionOf (AssetEvidence.linearIndex b) <;>
      simp [← clear]
  rw [inputs]
  simp only [readEvidence_ok_iff]
  constructor
  · rintro ⟨u,v,⟨x,hx,hu⟩,⟨y,hy,hv⟩,ok⟩
    exact ⟨x,y,u,v,hx,hy,hu,hv,ok⟩
  · rintro ⟨x,y,u,v,hx,hy,hu,hv,ok⟩
    exact ⟨u,v,⟨x,hx,hu⟩,⟨y,hy,hv⟩,ok⟩

end Assembly
end Gamelib
