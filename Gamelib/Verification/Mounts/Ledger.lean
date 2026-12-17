import Gamelib.Core.Foundation.Lists
import Gamelib.Presentation.Assembly.Attachments
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Ledger
import Gamelib.Verification.Mounts.Replay
import Gamelib.Verification.ReplayAudit.Basic

/-! Reconcile recorded exchanges with pooled, per-owner or per-slot attachment counts. -/

namespace Gamelib.MountPlan
variable {S A E I K D R C T : Type} [DecidableEq I] [DecidableEq K]
  (p : MountPlan S A E I K D R C)

/-- Track items across a set of possible slots. Check the underlying
mount plan as well to reject broken references and missing required paths. -/
def ledger (paths : S → List (MountPath I K)) (identify : Asset I D → T)
    (entries : E → List (Exchange T)) : Ledger S E T :=
  ⟨fun s => (p.parts s).mountedItems (paths s) identify,entries⟩

/-- Track selected attachments anywhere below a root. An invalid assembly
contributes no stock. Combine with replayAudit for structural diagnostics. -/
def attachmentLedger (root : S → I) (select : Asset I D → Option T)
    (entries : E → List (Exchange T)) : Ledger S E T where
  items s :=
    let parts := p.parts s
    (parts.mountedItems (parts.attachmentPaths (root s)) select).filterMap id
  entries := entries

private theorem eraseDups_unique {α : Type} [DecidableEq α] {xs : List α} (h : xs.Nodup) :
    xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp h
    rw [List.eraseDups_cons, List.filter_eq_self.mpr _, ih rest]
    intro b mem
    have ne : b ≠ a := by rintro rfl; contradiction
    simp [ne]

-- Only generated paths have a uniqueness guarantee. Keep deduplication in mountedItems
-- for paths supplied by the caller.
private def selectedItems (parts : Assembly I K D) (paths : List (MountPath I K))
    (select : Asset I D → Option T) : List T :=
  paths.filterMap fun q => (parts.resolve q.root q.path).bind select

private theorem selectedItems_eq (parts : Assembly I K D) (root : I)
    (select : Asset I D → Option T) :
    (parts.mountedItems (parts.attachmentPaths root) select).filterMap id =
      selectedItems parts (parts.attachmentPaths root) select := by
  rw [Assembly.mountedItems, eraseDups_unique (parts.attachmentPaths_nodup root),
    List.filterMap_filterMap]
  unfold selectedItems
  congr 1
  funext q
  cases parts.resolve q.root q.path <;> rfl

private def attachmentScan (root : S → I) (select : Asset I D → Option T)
    (entries : E → List (Exchange T)) : Ledger S E T where
  items s :=
    let parts := p.parts s
    selectedItems parts (parts.attachmentPaths (root s)) select
  entries := entries

@[csimp] private theorem attachmentLedger_eq : @attachmentLedger = @attachmentScan := by
  funext
  simp only [attachmentLedger, attachmentScan, selectedItems_eq]

theorem mem_attachmentLedger (root : S → I) (select : Asset I D → Option T)
    (entries : E → List (Exchange T)) (s : S) (k : T) :
    k ∈ (p.attachmentLedger root select entries).items s ↔
      (p.parts s).issues = [] ∧ ∃ path, path ≠ [] ∧ path.length ≤ (p.parts s).length ∧
        ∃ asset, (p.parts s).resolve (root s) path = some asset ∧ select asset = some k := by
  simp only [attachmentLedger,List.mem_filterMap,id_eq,Assembly.mem_mountedItems]
  constructor
  · rintro ⟨_,⟨q,mem,asset,hit,rfl⟩,selected⟩
    obtain ⟨valid,same,ne,bound⟩ := (p.parts s).attachmentPaths_bound mem
    rw [same] at hit
    exact ⟨valid,q.path,ne,bound,asset,hit,selected⟩
  · rintro ⟨valid,path,ne,bound,asset,hit,selected⟩
    exact ⟨_,⟨_,(p.parts s).attachmentPaths_complete valid hit ne bound,asset,hit,rfl⟩,selected⟩

variable (roots : S → List I) (game : System S A E)
variable (select : Asset I D → Option T) (entries : E → List (Exchange T))

/-- Pool placements across owners. Repeated root IDs contribute once.
Distinct roots define separate instances even when they share parts. -/
def pooledLedger : Ledger S E T where
  items s := (roots s).eraseDups.flatMap fun i =>
    (p.attachmentLedger (fun _ => i) select entries).items s
  entries := entries

-- Share the assembly check across roots while retaining the per-root specification.
private def pooledBatch : Ledger S E T where
  items s :=
    let ids := (roots s).eraseDups
    if ids.isEmpty then [] else
      let parts := p.parts s
      (parts.attachmentPathsFor ids).flatMap fun pair =>
        selectedItems parts pair.2 select
  entries := entries

@[csimp] private theorem pooledLedger_eq : @pooledLedger = @pooledBatch := by
  funext S A E I K D R C T di dk plan roster choose events
  simp only [pooledLedger, pooledBatch, attachmentLedger, Assembly.attachmentPathsFor_eq,
    List.flatMap_map, selectedItems_eq]
  congr 1
  funext s
  cases (roster s).eraseDups <;> rfl

theorem mem_pooledLedger (s : S) (k : T) :
    k ∈ (p.pooledLedger roots select entries).items s ↔
      ∃ i ∈ roots s, k ∈ (p.attachmentLedger (fun _ => i) select entries).items s := by
  simp [pooledLedger,List.mem_flatMap]

variable [DecidableEq T] (opening : List T)

/-- Check roots and mount rules before reconciling pooled stock. -/
def attachmentAudit :=
  (p.requireRoots roots).replayAudit.combine ((p.pooledLedger roots select entries).audit opening)

/-- Check mount rules first, then use a hash map for pooled item counts. -/
def attachmentAuditIndexed [Hashable T] :=
  (p.requireRoots roots).replayAudit.combine
    ((p.pooledLedger roots select entries).auditIndexed opening)

theorem attachmentAuditIndexed_eq [Hashable T] :
    p.attachmentAuditIndexed roots select entries opening = p.attachmentAudit roots select entries opening := by
  rw [attachmentAuditIndexed, Ledger.auditIndexed_eq, attachmentAudit]

theorem attachmentAudit_valid :
    (p.attachmentAudit roots select entries opening).Valid game ↔
      p.replayAudit.Valid game ∧
      (∀ s, game.Reachable s → ∀ i ∈ roots s, ((p.parts s).findPart i).isSome) ∧
      ((p.pooledLedger roots select entries).audit opening).Valid game := by
  rw [attachmentAudit,ReplayAudit.combine_valid,requireRoots_valid,and_assoc]

theorem pooledStock (s : S) (k : T) :
    (p.pooledLedger roots select entries).stock s k =
      ((roots s).eraseDups.map fun i =>
        (p.attachmentLedger (fun _ => i) select entries).stock s k).sum :=
  List.count_flatMap

/-- A valid pooled audit guarantees the required owners and the final inventory
on every successful replay, even without a finite action set. -/
theorem attachment_balance_of_valid
    (valid : (p.attachmentAudit roots select entries opening).Valid game)
    {path : List A} {out : Change S E} (run : game.replay path = some out) :
    (∀ i ∈ roots out.state, ((p.parts out.state).findPart i).isSome) ∧
      Exchange.run (Exchange.inventory opening) (out.signals.flatMap entries) =
        some (fun k => ((roots out.state).eraseDups.map fun i =>
          (p.attachmentLedger (fun _ => i) select entries).stock out.state k).sum) := by
  obtain ⟨_,present,stock⟩ := (p.attachmentAudit_valid roots game select entries opening).mp valid
  refine ⟨present _ (game.run_reachable .start (actions := path) run),?_⟩
  rw [← funext (p.pooledStock roots select entries out.state)]
  exact Ledger.balance_of_valid _ game stock run

/-- Every successful replay ends with all listed owners present and their
combined counts equal to the opening inventory adjusted by ordered events. -/
theorem attachment_balance [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions : List A} {limit : Nat}
    (clear : (p.attachmentAudit roots select entries opening).findIssue game actions limit =
      .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a c, game.step s a = some c → a ∈ actions)
    {path : List A} {out : Change S E} (run : game.replay path = some out) :
    (∀ i ∈ roots out.state, ((p.parts out.state).findPart i).isSome) ∧
      Exchange.run (Exchange.inventory opening) (out.signals.flatMap entries) =
        some (fun k => ((roots out.state).eraseDups.map fun i =>
          (p.attachmentLedger (fun _ => i) select entries).stock out.state k).sum) := by
  exact p.attachment_balance_of_valid roots game select entries opening
    (ReplayAudit.findIssue_unreachable _ game clear covers) run

end Gamelib.MountPlan

namespace Gamelib.MountPlan
variable {S A E I K D R C T : Type} [DecidableEq I] [DecidableEq K]
  (p : MountPlan S A E I K D R C) (roots : S → List I) (game : System S A E)
  (select : Asset I D → Option T) (entries : E → List (Exchange (I × T)))

/-- Track which owner holds each selected attachment. -/
def ownerLedger : Ledger S E (I × T) :=
  Ledger.byOwner roots (fun i => (p.attachmentLedger (fun _ => i) select (fun _ => [])).items)
    entries

private def ownerBatch : Ledger S E (I × T) where
  items s :=
    let ids := (roots s).eraseDups
    if ids.isEmpty then [] else
      let parts := p.parts s
      (parts.attachmentPathsFor ids).flatMap fun pair =>
        (selectedItems parts pair.2 select).map (pair.1, ·)
  entries := entries

@[csimp] private theorem ownerLedger_eq : @ownerLedger = @ownerBatch := by
  funext S A E I K D R C T di dk plan roster choose events
  simp only [ownerLedger, ownerBatch, Ledger.byOwner, attachmentLedger,
    Assembly.attachmentPathsFor_eq, List.flatMap_map, selectedItems_eq]
  congr 1
  funext s
  cases (roster s).eraseDups <;> rfl

theorem ownerLedger_items (pooled : E → List (Exchange T)) (s : S) :
    ((p.ownerLedger roots select entries).items s).map Prod.snd =
      (p.pooledLedger roots select pooled).items s :=
  Ledger.byOwner_items roots _ entries s

variable [DecidableEq T] (opening : List (I × T))

/-- Require the listed owners and check every handoff against the event stream. -/
def ownerAudit :=
  (p.requireRoots roots).replayAudit.combine ((p.ownerLedger roots select entries).audit opening)

/-- Check mount rules first, then use a hash map for counts by owner and item. -/
def ownerAuditIndexed [Hashable I] [Hashable T] :=
  (p.requireRoots roots).replayAudit.combine
    ((p.ownerLedger roots select entries).auditIndexed opening)

theorem ownerAuditIndexed_eq [Hashable I] [Hashable T] :
    p.ownerAuditIndexed roots select entries opening = p.ownerAudit roots select entries opening := by
  rw [ownerAuditIndexed, Ledger.auditIndexed_eq, ownerAudit]

theorem ownerAudit_valid :
    (p.ownerAudit roots select entries opening).Valid game ↔
      p.replayAudit.Valid game ∧
      (∀ s, game.Reachable s → ∀ i ∈ roots s, ((p.parts s).findPart i).isSome) ∧
      ((p.ownerLedger roots select entries).audit opening).Valid game := by
  rw [ownerAudit,ReplayAudit.combine_valid,requireRoots_valid,and_assoc]

theorem owner_balance (game : System S A E)
    (valid : (p.ownerAudit roots select entries opening).Valid game)
    {path : List A} {out : Change S E} (run : game.replay path = some out) :
    Exchange.run (Exchange.inventory opening) (out.signals.flatMap entries) =
      some (fun (i,k) => if i ∈ roots out.state then
        (p.attachmentLedger (fun _ => i) select (fun _ => [])).stock out.state k else 0) := by
  have stock := ((p.ownerAudit_valid roots game select entries opening).mp valid).2.2
  refine (Ledger.balance_of_valid _ game stock run).trans ?_
  congr 1
  funext pair
  exact Ledger.byOwner_stock roots _ entries out.state pair.1 pair.2

end Gamelib.MountPlan

namespace Gamelib.MountPlan
variable {S A E I K D R C T : Type} [DecidableEq I] [DecidableEq K]
  (p : MountPlan S A E I K D R C) (roots : S → List I) (game : System S A E)
  (select : Asset I D → Option T) (entries : E → List (Exchange (MountPath I K × T)))

/-- Use the full root and slot path as the account for each selected item. -/
def placementLedger : Ledger S E (MountPath I K × T) :=
  Ledger.byOwner (fun s => (roots s).eraseDups.flatMap (p.parts s).attachmentPaths)
    (fun q s => ((p.parts s).resolve q.root q.path |>.bind select).toList) entries

private theorem distinctPaths (parts : Assembly I K D) (ids : List I) :
    (ids.eraseDups.flatMap parts.attachmentPaths).eraseDups =
      ids.eraseDups.flatMap parts.attachmentPaths := by
  apply eraseDups_unique
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨fun i _ => parts.attachmentPaths_nodup i, (eraseDups_nodup ids).imp ?_⟩
  intro i j ne q hq r hr same
  subst r
  exact ne ((parts.attachmentPaths_bound hq).2.1.symm.trans
    (parts.attachmentPaths_bound hr).2.1)

private def placementBatch : Ledger S E (MountPath I K × T) where
  items s :=
    let ids := (roots s).eraseDups
    if ids.isEmpty then [] else
      let parts := p.parts s
      let paths := (parts.attachmentPathsFor ids).flatMap Prod.snd
      paths.flatMap fun q =>
        ((parts.resolve q.root q.path |>.bind select).toList).map (q, ·)
  entries := entries

@[csimp] private theorem placementLedger_eq : @placementLedger = @placementBatch := by
  funext S A E I K D R C T di dk plan roster choose events
  simp only [placementLedger, placementBatch, Ledger.byOwner, Assembly.attachmentPathsFor_eq,
    List.flatMap_map, distinctPaths]
  congr 1
  funext s
  cases (roster s).eraseDups <;> rfl

variable [DecidableEq T]

/-- A placement holds at most one selected item. Empty paths name owners
and do not contribute to their own inventories. -/
theorem placement_stock (s : S) (q : MountPath I K) (k : T) :
    (p.placementLedger roots select entries).stock s (q,k) =
      if (p.parts s).issues = [] ∧ q.root ∈ roots s ∧ q.path ≠ [] ∧
        q.path.length ≤ (p.parts s).length ∧
        ((p.parts s).resolve q.root q.path).bind select = some k then 1 else 0 := by
  unfold placementLedger
  rw [Ledger.byOwner_stock]
  have count (x : Option T) : x.toList.count k = if x = some k then 1 else 0 := by
    cases x with
    | none => simp
    | some v => by_cases eq : v = k <;> simp [eq]
  rw [count]
  split
  · rename_i mem
    obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp mem
    obtain ⟨valid,same,ne,bound⟩ := (p.parts s).attachmentPaths_bound hq
    have listed : q.root ∈ roots s := same.symm ▸ List.mem_eraseDups.mp hi
    simp [valid,listed,ne,bound]
  · rename_i absent
    symm
    apply ite_eq_right
    rintro ⟨valid,listed,ne,bound,hit⟩
    obtain ⟨asset,resolved,_⟩ := Option.bind_eq_some_iff.mp hit
    exact absent (List.mem_flatMap.mpr ⟨q.root,List.mem_eraseDups.mpr listed,
      (p.parts s).attachmentPaths_complete valid resolved ne bound⟩)

variable (opening : List (MountPath I K × T))

/-- Check recorded movements between slots, including moves within one owner. -/
def placementAudit :=
  (p.requireRoots roots).replayAudit.combine ((p.placementLedger roots select entries).audit opening)

/-- Check mount rules first, then use a hash map for counts by full slot path and item. -/
def placementAuditIndexed [Hashable I] [Hashable K] [Hashable T] :=
  (p.requireRoots roots).replayAudit.combine
    ((p.placementLedger roots select entries).auditIndexed opening)

theorem placementAuditIndexed_eq [Hashable I] [Hashable K] [Hashable T] :
    p.placementAuditIndexed roots select entries opening = p.placementAudit roots select entries opening := by
  rw [placementAuditIndexed, Ledger.auditIndexed_eq, placementAudit]

theorem placementAudit_valid :
    (p.placementAudit roots select entries opening).Valid game ↔
      p.replayAudit.Valid game ∧
      (∀ s, game.Reachable s → ∀ i ∈ roots s, ((p.parts s).findPart i).isSome) ∧
      ((p.placementLedger roots select entries).audit opening).Valid game := by
  rw [placementAudit,ReplayAudit.combine_valid,requireRoots_valid,and_assoc]

theorem placement_balance (game : System S A E)
    (valid : (p.placementAudit roots select entries opening).Valid game)
    {path : List A} {out : Change S E} (run : game.replay path = some out) :
    Exchange.run (Exchange.inventory opening) (out.signals.flatMap entries) =
      some ((p.placementLedger roots select entries).stock out.state) :=
  Ledger.balance_of_valid _ game ((p.placementAudit_valid roots game select entries opening).mp valid).2.2 run

end Gamelib.MountPlan
