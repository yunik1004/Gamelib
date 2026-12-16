import Gamelib.Presentation.Assembly
import Gamelib.Verification.Ledger
import Gamelib.Verification.ReplayAudit
import Gamelib.Verification.Reachability

namespace Gamelib

/-- State-specific mounts and directed comparisons across accepted actions. -/
structure MountPlan (S A E I K D R C : Type) where
  parts : S → Assembly I K D
  accept : R → Asset I D → Bool
  rules : S → List (MountSpec I K R)
  compare : C → Asset I D → Asset I D → Bool
  changes : S → A → Change S E → List (MountPair I K C)

namespace MountPlan
variable {S A E I K D R C : Type} [DecidableEq I] [DecidableEq K]
  (p : MountPlan S A E I K D R C) (game : System S A E)

def audit (s : S) := (p.parts s).audit p.accept (p.rules s)

def auditStep (s : S) (a : A) (out : Change S E) :=
  (p.parts s).auditChange p.compare (p.parts out.state) p.accept
    (p.rules s) (p.rules out.state) (p.changes s a out)

def ValidStep (s : S) (a : A) (out : Change S E) : Prop :=
  p.audit s = [] ∧ p.audit out.state = [] ∧
    ∀ pair ∈ p.changes s a out, (p.parts s).MeetsAcross p.compare (p.parts out.state) pair

theorem auditStep_iff (s : S) (a : A) (out : Change S E) :
    p.auditStep s a out = [] ↔ p.ValidStep s a out :=
  Assembly.auditChange_iff ..

/-- Check the opening assembly and every accepted transition. -/
def replayAudit : ReplayAudit S A E (MountChangeIssue I K R C) where
  initial s := (p.audit s).head?.map MountChangeIssue.before
  step s a out := (p.auditStep s a out).head?

theorem replayAudit_valid :
    p.replayAudit.Valid game ↔ (∀ s, game.Reachable s → p.audit s = []) ∧
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → p.ValidStep s a out := by
  simp only [ReplayAudit.Valid,replayAudit,Option.map_eq_none_iff,List.head?_eq_none_iff,auditStep_iff]
  constructor
  · rintro ⟨initial,valid⟩
    refine ⟨?_,valid⟩
    intro s seen
    cases seen with
    | start => exact initial
    | next prev step => exact (valid _ prev _ _ step).2.1
  · exact fun h => ⟨h.1 _ .start,h.2⟩

/-- Keep the complete opening audit and each accepted transition's full report.
A failing snapshot blocks comparisons on that transition, as in `auditStep`. -/
def fullAudit : ReplayAudit S A E (List (MountChangeIssue I K R C)) :=
  ReplayAudit.ofLists (fun s => (p.audit s).map .before) p.auditStep

/-- Keeping the first entry of each batch recovers the original replay audit. -/
theorem fullAudit_head : p.fullAudit.filterMap List.head? = p.replayAudit := by
  rw [fullAudit,ReplayAudit.ofLists_head]
  simp [replayAudit]

theorem fullAudit_valid : p.fullAudit.Valid game ↔ p.replayAudit.Valid game := by
  rw [fullAudit,ReplayAudit.ofLists_valid]
  simp [ReplayAudit.Valid,replayAudit]

/-- The selected audit passes exactly when the opening and every reachable
accepted transition have no matching entry in their complete reports. -/
theorem fullAudit_filterEach_valid {F : Type} (select : MountChangeIssue I K R C → Option F) :
    (p.fullAudit.filterEach select).Valid game ↔
      (∀ d ∈ p.audit game.initial, select (.before d) = none) ∧
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
        ∀ d ∈ p.auditStep s a out, select d = none := by
  rw [fullAudit,ReplayAudit.ofLists_filterEach,ReplayAudit.ofLists_valid]
  simp [List.filterMap_eq_nil_iff]

/-- Report the opening failure or the first failed accepted transition.
A rejected input ends the replay. -/
def diagnose (path : List A) : Option (MountChangeIssue I K R C) :=
  p.replayAudit.diagnose game path

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- Find a shortest replay that exposes a mount problem, including depth zero. -/
def findIssue (actions : List A) (limit : Nat) : RouteResult A :=
  p.replayAudit.findIssue game actions limit

theorem findIssue_spec (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧ (p.diagnose game path).isSome)
      limit (p.findIssue game actions limit) := by
  exact p.replayAudit.findIssue_spec game actions limit

/-- A shortest witness replays successfully. A nonempty witness ends
on the exact transition responsible for the reported issue. -/
theorem findIssue_last {actions : List A} {limit : Nat} {path : List A}
    (found : p.findIssue game actions limit = .found path) :
    (path = [] ∧ p.audit game.initial ≠ []) ∨
    ∃ setup a before out err, path = setup ++ [a] ∧ game.replay setup = some before ∧
      game.step before.state a = some out ∧ err ∈ p.auditStep before.state a out ∧
      p.diagnose game path = some err := by
  rcases p.replayAudit.findIssue_last game found with initial | later
  · exact .inl ⟨initial.1,by simpa [replayAudit] using initial.2⟩
  · obtain ⟨setup,a,before,out,err,eq,run,step,hit,first⟩ := later
    exact .inr ⟨setup,a,before,out,err,eq,run,step,List.mem_of_mem_head? hit,first⟩

theorem findIssue_unreachable {actions : List A} {limit : Nat}
    (clear : p.findIssue game actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions) :
    (∀ s, game.Reachable s → p.audit s = []) ∧
    ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → p.ValidStep s a out := by
  exact (p.replayAudit_valid game).mp (p.replayAudit.findIssue_unreachable game clear covers)

end MountPlan
end Gamelib

namespace Gamelib.Assembly
variable {I K D T : Type} [DecidableEq I] [DecidableEq K] (parts : Assembly I K D)
  (paths : List (MountPath I K)) (identify : Asset I D → T)

/-- Count each distinct path once. Empty slots contribute nothing.
Two paths to the same asset still represent two placements. -/
def mountedItems : List T :=
  paths.eraseDups.filterMap fun path => (parts.resolve path.root path.path).map identify

theorem mem_mountedItems (k : T) :
    k ∈ parts.mountedItems paths identify ↔
      ∃ p ∈ paths, ∃ asset, parts.resolve p.root p.path = some asset ∧ identify asset = k := by
  simp [mountedItems,List.mem_filterMap]

theorem count_mountedItems [DecidableEq T] (k : T) :
    (parts.mountedItems paths identify).count k =
      (paths.eraseDups.filter fun p =>
        (parts.resolve p.root p.path).any fun asset => identify asset == k).length := by
  unfold mountedItems
  induction paths.eraseDups with
  | nil => simp
  | cons p rest ih =>
    cases h : parts.resolve p.root p.path with
    | none => simp [h,ih]
    | some asset => by_cases eq : identify asset = k <;> simp [h,eq,ih]

end Gamelib.Assembly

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

/-- Require each listed root before checking the existing mount rules. -/
def requireRoots (roots : S → List I) : MountPlan S A E I K D R C :=
  {p with rules := fun s =>
    ((roots s).map fun i => {root := i, path := []}) ++ p.rules s}

variable (roots : S → List I) (game : System S A E)

theorem requireRoots_audit (s : S) :
    (p.requireRoots roots).audit s = [] ↔ p.audit s = [] ∧
      ∀ i ∈ roots s, ((p.parts s).findPart i).isSome := by
  simp [audit,requireRoots,Assembly.audit_iff,List.mem_append,or_imp,forall_and,
    Assembly.Meets,Option.isSome_iff_exists]
  grind

theorem requireRoots_valid :
    (p.requireRoots roots).replayAudit.Valid game ↔ p.replayAudit.Valid game ∧
      ∀ s, game.Reachable s → ∀ i ∈ roots s, ((p.parts s).findPart i).isSome := by
  rw [replayAudit_valid,replayAudit_valid]
  simp only [ValidStep,requireRoots_audit]
  constructor
  · rintro ⟨states,steps⟩
    refine ⟨⟨fun s h => (states s h).1,?_⟩,fun s h => (states s h).2⟩
    intro s h a out step
    obtain ⟨before,after,pairs⟩ := steps s h a out step
    exact ⟨before.1,after.1,pairs⟩
  · rintro ⟨⟨states,steps⟩,present⟩
    refine ⟨fun s h => ⟨states s h,present s h⟩,?_⟩
    intro s h a out step
    obtain ⟨before,after,pairs⟩ := steps s h a out step
    exact ⟨⟨before,present s h⟩,⟨after,present _ (.next h step)⟩,pairs⟩

variable (select : Asset I D → Option T) (entries : E → List (Exchange T))

/-- Pool placements across owners. Repeated root IDs contribute once.
Distinct roots define separate instances even when they share parts. -/
def pooledLedger : Ledger S E T where
  items s := (roots s).eraseDups.flatMap fun i =>
    (p.attachmentLedger (fun _ => i) select entries).items s
  entries := entries

theorem mem_pooledLedger (s : S) (k : T) :
    k ∈ (p.pooledLedger roots select entries).items s ↔
      ∃ i ∈ roots s, k ∈ (p.attachmentLedger (fun _ => i) select entries).items s := by
  simp [pooledLedger,List.mem_flatMap]

variable [DecidableEq T] (opening : List T)

/-- Check roots and mount rules before reconciling pooled stock. -/
def attachmentAudit :=
  (p.requireRoots roots).replayAudit.combine ((p.pooledLedger roots select entries).audit opening)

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
  have valid := ReplayAudit.findIssue_unreachable _ game clear covers
  obtain ⟨_,present,stock⟩ := (p.attachmentAudit_valid roots game select entries opening).mp valid
  refine ⟨present _ (game.run_reachable .start (actions := path) run),?_⟩
  rw [← funext (p.pooledStock roots select entries out.state)]
  exact Ledger.balance_of_valid _ game stock run

end Gamelib.MountPlan

namespace Gamelib.MountPlan
variable {S A E I K D R C T : Type} [DecidableEq I] [DecidableEq K]
  (p : MountPlan S A E I K D R C) (roots : S → List I)
  (select : Asset I D → Option T) (entries : E → List (Exchange (I × T)))

/-- Track which owner holds each selected attachment. -/
def ownerLedger : Ledger S E (I × T) :=
  Ledger.byOwner roots (fun i => (p.attachmentLedger (fun _ => i) select (fun _ => [])).items)
    entries

theorem ownerLedger_items (pooled : E → List (Exchange T)) (s : S) :
    ((p.ownerLedger roots select entries).items s).map Prod.snd =
      (p.pooledLedger roots select pooled).items s :=
  Ledger.byOwner_items roots _ entries s

variable [DecidableEq T] (opening : List (I × T))

/-- Require the listed owners and check every handoff against the event stream. -/
def ownerAudit :=
  (p.requireRoots roots).replayAudit.combine ((p.ownerLedger roots select entries).audit opening)

theorem owner_balance (game : System S A E)
    (valid : (p.ownerAudit roots select entries opening).Valid game)
    {path : List A} {out : Change S E} (run : game.replay path = some out) :
    Exchange.run (Exchange.inventory opening) (out.signals.flatMap entries) =
      some (fun (i,k) => if i ∈ roots out.state then
        (p.attachmentLedger (fun _ => i) select (fun _ => [])).stock out.state k else 0) := by
  have stock := ((ReplayAudit.combine_valid _ _ game).mp valid).2
  refine (Ledger.balance_of_valid _ game stock run).trans ?_
  congr 1
  funext pair
  exact Ledger.byOwner_stock roots _ entries out.state pair.1 pair.2

end Gamelib.MountPlan

namespace Gamelib.MountPlan
variable {S A E I K D R C T : Type} [DecidableEq I] [DecidableEq K]
  (p : MountPlan S A E I K D R C) (roots : S → List I)
  (select : Asset I D → Option T) (entries : E → List (Exchange (MountPath I K × T)))

/-- Use the full root and slot path as the account for each selected item. -/
def placementLedger : Ledger S E (MountPath I K × T) :=
  Ledger.byOwner (fun s => (roots s).eraseDups.flatMap (p.parts s).attachmentPaths)
    (fun q s => ((p.parts s).resolve q.root q.path |>.bind select).toList) entries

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

theorem placement_balance (game : System S A E)
    (valid : (p.placementAudit roots select entries opening).Valid game)
    {path : List A} {out : Change S E} (run : game.replay path = some out) :
    Exchange.run (Exchange.inventory opening) (out.signals.flatMap entries) =
      some ((p.placementLedger roots select entries).stock out.state) :=
  Ledger.balance_of_valid _ game ((ReplayAudit.combine_valid _ _ game).mp valid).2 run

end Gamelib.MountPlan
