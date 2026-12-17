import Gamelib.Core.Foundation.Lists
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Presentation.ContentRepair.Waivers
import Gamelib.Verification.Mounts.Basic
import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.StateSet

namespace Gamelib

/-- A failed structural check names its state. A successful survey retains
the individual reviews and the shared list of necessary exceptions. -/
inductive WaiverSurvey (S I K R : Type) where
  | blocked (state : S) (issues : List (MountIssue I K R))
  | reviewed (rows : List (S × WaiverReview I K R)) (active : List (MountWaiver I K R))
  deriving DecidableEq, Repr

/-- The result of an exception review without the individual state rows. -/
inductive WaiverSummary (S I K R : Type) where
  | blocked (state : S) (issues : List (MountIssue I K R))
  | active (waivers : List (MountWaiver I K R))
  deriving DecidableEq, Repr

def WaiverSurvey.summary {S I K R : Type} : WaiverSurvey S I K R → WaiverSummary S I K R
  | .blocked s errors => .blocked s errors
  | .reviewed _ active => .active active

namespace MountPlan
variable {S A E I K D R C : Type} [DecidableEq I] [DecidableEq K] [DecidableEq R]
  (p : MountPlan S A E I K D R C) (waivers : List (MountWaiver I K R))

/-- Resolve each exception against the assembly in the state being checked.
Transition comparisons are unchanged. -/
def withWaivers : MountPlan S A E I K D R C :=
  {p with rules := fun s =>
    (p.parts s).filterRules (Assembly.requiresMountRule waivers) (p.rules s)}

theorem audit_withWaivers (s : S) :
    (p.withWaivers waivers).audit s =
      (p.parts s).auditWithWaivers p.accept (p.rules s) waivers := by
  unfold audit withWaivers
  rw [Assembly.audit_filterRules]
  rfl

private def collect : List S →
    Except (S × List (MountIssue I K R)) (List (S × WaiverReview I K R))
  | [] => .ok []
  | s :: rest =>
    match (p.parts s).reviewWaivers p.accept (p.rules s) waivers with
    | .error errors => .error (s,errors)
    | .ok row => (collect rest).map ((s,row) :: ·)

-- Accumulate rows in reverse and share the deduplicated input across states.
private def collectRev (unique : waivers.Nodup) :
    List S → List (S × WaiverReview I K R) →
    Except (S × List (MountIssue I K R)) (List (S × WaiverReview I K R))
  | [], acc => .ok acc.reverse
  | s :: rest, acc =>
    match (p.parts s).reviewDistinctWaivers p.accept (p.rules s) waivers unique with
    | .error errors => .error (s,errors)
    | .ok row => collectRev unique rest ((s,row) :: acc)

private theorem collectRev_eq (states : List S) (acc : List (S × WaiverReview I K R)) :
    p.collectRev waivers.eraseDups (eraseDups_nodup _) states acc =
      (p.collect waivers states).map (acc.reverse ++ ·) := by
  induction states generalizing acc with
  | nil => simp [collectRev,collect,Except.map]
  | cons s states ih =>
    rw [collectRev,collect,← Assembly.reviewWaivers]
    cases (p.parts s).reviewWaivers p.accept (p.rules s) waivers with
    | error => rfl
    | ok row =>
      simp only [ih,List.reverse_cons,List.append_assoc,List.singleton_append]
      cases p.collect waivers states <;> rfl

private def collectFast (states : List S) :=
  p.collectRev waivers.eraseDups (eraseDups_nodup _) states []

@[csimp] private theorem collect_fast : @collect = @collectFast := by
  funext S A E I K D R C _ _ _ p waivers states
  rw [collectFast,collectRev_eq]
  cases p.collect waivers states <;> rfl

private theorem collect_spec (states : List S) :
    match p.collect waivers states with
    | .error (s,errors) =>
        (p.parts s).reviewWaivers p.accept (p.rules s) waivers = .error errors ∧
        ∃ earlier later, states = earlier ++ s :: later ∧
          ∀ t ∈ earlier, ∃ r, (p.parts t).reviewWaivers p.accept (p.rules t) waivers = .ok r
    | .ok rows => rows.map Prod.fst = states ∧ ∀ s r, (s,r) ∈ rows ↔ s ∈ states ∧
        (p.parts s).reviewWaivers p.accept (p.rules s) waivers = .ok r := by
  induction states with
  | nil => simp [collect]
  | cons s states ih =>
    rw [collect]
    cases eq : (p.parts s).reviewWaivers p.accept (p.rules s) waivers with
    | error e => exact ⟨eq,[],states,rfl,by simp⟩
    | ok row =>
      cases h : p.collect waivers states with
      | error e =>
        obtain ⟨t,err⟩ := e
        rw [h] at ih
        obtain ⟨failed,earlier,later,order,prev⟩ := ih
        refine ⟨failed,s :: earlier,later,by rw [order]; rfl,?_⟩
        intro u mem
        rcases List.mem_cons.mp mem with rfl|m
        · exact ⟨row,eq⟩
        · exact prev u m
      | ok rows =>
        rw [h] at ih
        refine ⟨congrArg (s :: ·) ih.1,?_⟩
        intro t r
        change (t,r) ∈ (s,row) :: rows ↔ _
        rw [List.mem_cons,ih.2,List.mem_cons,Prod.mk.injEq]
        grind

/-- Review the listed states in order. Keep each exception active in any
state once, in the order it first occurs in the input exception list. -/
def reviewWaivers (states : List S) : WaiverSurvey S I K R :=
  match p.collect waivers states with
  | .error (s,errors) => .blocked s errors
  | .ok rows =>
    .reviewed rows (waivers.eraseDups.filter fun w => rows.any fun r => r.2.active.contains w)

-- Remove each exception from consideration on its first use. Keep checking
-- for structural errors even after every exception has been used.
private def unused : List S → List (MountWaiver I K R) →
    Except (S × List (MountIssue I K R)) (List (MountWaiver I K R))
  | [], pending => .ok pending
  | s :: rest, pending =>
    let issues := p.audit s
    match issues.filter Assembly.blocksReview with
    | [] => unused rest (pending.filter fun w => !issues.contains w.rejection)
    | errors => .error (s,errors)

private theorem unused_eq (states : List S) (pending : List (MountWaiver I K R))
    (sub : pending ⊆ waivers) :
    p.unused states pending = (p.collect waivers states).map fun rows =>
      pending.filter fun w => !(rows.any fun r => r.2.active.contains w) := by
  induction states generalizing pending with
  | nil => simp [unused,collect,Except.map]; exact (List.filter_eq_self.mpr (by simp)).symm
  | cons s states ih =>
    rw [unused,collect]
    unfold audit Assembly.reviewWaivers Assembly.reviewDistinctWaivers
    dsimp only
    cases ((p.parts s).audit p.accept (p.rules s)).filter Assembly.blocksReview with
    | cons => rfl
    | nil =>
      rw [ih _ (List.Subset.trans (List.filter_sublist.subset) sub)]
      cases p.collect waivers states with
      | error => rfl
      | ok rows =>
        simp only [Except.map,List.filter_filter,List.any_cons]
        apply congrArg Except.ok
        apply List.filter_congr
        intro w m
        simp [List.mem_eraseDups,sub m,Bool.and_comm]

/-- Compute just the necessary exceptions. Retain no per-state reviews. -/
def activeWaivers (states : List S) : WaiverSummary S I K R :=
  let unique := waivers.eraseDups
  match p.unused states unique with
  | .error (s,errors) => .blocked s errors
  | .ok pending => .active (unique.filter fun w => !pending.contains w)

/-- The streaming scan returns the same exceptions in the same order, or the
same first blocked state and issues, as the full survey. -/
theorem activeWaivers_eq (states : List S) :
    p.activeWaivers waivers states = (p.reviewWaivers waivers states).summary := by
  unfold activeWaivers reviewWaivers
  dsimp only
  rw [p.unused_eq waivers states _ (fun _ h => List.mem_eraseDups.mp h)]
  cases p.collect waivers states with
  | error e => cases e; rfl
  | ok rows =>
    simp only [Except.map,WaiverSurvey.summary]
    apply congrArg WaiverSummary.active
    apply List.filter_congr
    intro w mem
    apply Bool.eq_iff_iff.mpr
    simp [List.mem_filter,mem]

/-- Successful reviews preserve the state list, including repeats. On failure,
every state preceding the reported one has a successful structural check. -/
theorem reviewWaivers_order (states : List S) :
    match p.reviewWaivers waivers states with
    | .blocked s errors =>
        (p.parts s).reviewWaivers p.accept (p.rules s) waivers = .error errors ∧
        ∃ earlier later, states = earlier ++ s :: later ∧
          ∀ t ∈ earlier, ∃ r, (p.parts t).reviewWaivers p.accept (p.rules t) waivers = .ok r
    | .reviewed rows active => rows.map Prod.fst = states ∧ active.Sublist waivers.eraseDups := by
  have spec := p.collect_spec waivers states
  unfold reviewWaivers
  cases h : p.collect waivers states with
  | error e =>
    obtain ⟨s,err⟩ := e
    rw [h] at spec
    exact spec
  | ok rows =>
    rw [h] at spec
    exact ⟨spec.1,List.filter_sublist⟩

def SurveySpec (scope : S → Prop) : WaiverSurvey S I K R → Prop
  | .blocked s errors => scope s ∧
      (p.parts s).reviewWaivers p.accept (p.rules s) waivers = .error errors
  | .reviewed rows active =>
    (∀ s, scope s → ∃ r, (s,r) ∈ rows) ∧
    (∀ s r, (s,r) ∈ rows ↔ scope s ∧
      (p.parts s).reviewWaivers p.accept (p.rules s) waivers = .ok r) ∧
    active.Nodup ∧
    (∀ w, w ∈ active ↔ w ∈ waivers ∧ ∃ s, scope s ∧ w.rejection ∈ p.audit s) ∧
    (∀ s, scope s → (p.withWaivers waivers).audit s = (p.withWaivers active).audit s) ∧
    ∀ other, (∀ s, scope s → (p.withWaivers waivers).audit s = (p.withWaivers other).audit s) →
      active ⊆ other

theorem reviewWaivers_spec (states : List S) {scope : S → Prop}
    (covers : ∀ s, s ∈ states ↔ scope s) :
    p.SurveySpec waivers scope (p.reviewWaivers waivers states) := by
  have spec := p.collect_spec waivers states
  unfold reviewWaivers
  cases h : p.collect waivers states with
  | error e =>
    obtain ⟨s,err⟩ := e
    rw [h] at spec
    obtain ⟨failed,earlier,later,order,_⟩ := spec
    exact ⟨(covers s).mp (by simp [order]),failed⟩
  | ok rows =>
    rw [h] at spec
    obtain ⟨order,row⟩ := spec
    have present : ∀ s, scope s → ∃ r, (s,r) ∈ rows := by
      intro s hs
      have mem := (covers s).mpr hs
      rw [← order] at mem
      obtain ⟨⟨t,r⟩,m,rfl⟩ := List.mem_map.mp mem
      exact ⟨r,m⟩
    let active := waivers.eraseDups.filter fun w => rows.any fun r => r.2.active.contains w
    have needed (w : MountWaiver I K R) :
        w ∈ active ↔ w ∈ waivers ∧ ∃ s, scope s ∧ w.rejection ∈ p.audit s := by
      simp only [active,List.mem_eraseDups,List.mem_filter,List.any_eq_true,List.contains_iff_mem]
      constructor
      · rintro ⟨listed,⟨s,r⟩,m,hit⟩
        obtain ⟨hs,ok⟩ := (row s r).mp m
        have check := (p.parts s).reviewWaivers_spec p.accept (p.rules s) waivers ok
        exact ⟨listed,s,(covers s).mp hs,((check.2.2.2.2 w).1.mp hit).2⟩
      · rintro ⟨listed,s,hs,hit⟩
        obtain ⟨r,m⟩ := present s hs
        have ok := ((row s r).mp m).2
        have check := (p.parts s).reviewWaivers_spec p.accept (p.rules s) waivers ok
        exact ⟨listed,(s,r),m,(check.2.2.2.2 w).1.mpr ⟨listed,hit⟩⟩
    refine ⟨present,fun s r => by rw [row,covers],(eraseDups_nodup waivers).filter _,needed,?_,?_⟩
    · intro s hs
      rw [audit_withWaivers,audit_withWaivers,Assembly.auditWithWaivers_eq_iff]
      intro w hit
      exact ⟨fun m => (needed w).mpr ⟨m,s,hs,hit⟩,fun m => ((needed w).mp m).1⟩
    · intro other same w mem
      obtain ⟨listed,s,hs,hit⟩ := (needed w).mp mem
      specialize same s hs
      rw [audit_withWaivers,audit_withWaivers,Assembly.auditWithWaivers_eq_iff] at same
      exact (same w hit).mp listed

private def changed (other : List (MountWaiver I K R)) :=
  (waivers ++ other).eraseDups.filter fun w => waivers.contains w != other.contains w

/-- Exceptions that suppress a rejection in just one of the two audits.
Keep the first occurrence, checking the original list before the replacement. -/
def waiverChanges (other : List (MountWaiver I K R)) (s : S) :=
  let issues := p.audit s
  (changed waivers other).filter fun w => issues.contains w.rejection

theorem mem_waiverChanges (other : List (MountWaiver I K R)) (s : S) (w : MountWaiver I K R) :
    w ∈ p.waiverChanges waivers other s ↔
      w.rejection ∈ p.audit s ∧ ¬(w ∈ waivers ↔ w ∈ other) := by
  simp only [waiverChanges,changed,List.mem_filter,List.mem_eraseDups,List.mem_append,
    bne_iff_ne,List.contains_iff_mem]
  by_cases h : w ∈ waivers <;> by_cases k : w ∈ other <;> simp [h,k]

theorem waiverChanges_empty (other : List (MountWaiver I K R)) (s : S) :
    p.waiverChanges waivers other s = [] ↔
      (p.withWaivers waivers).audit s = (p.withWaivers other).audit s := by
  rw [audit_withWaivers,audit_withWaivers,Assembly.auditWithWaivers_eq_iff]
  constructor
  · intro empty w hit
    have no : w ∉ p.waiverChanges waivers other s := by simp [empty]
    exact Classical.byContradiction fun diff =>
      no ((p.mem_waiverChanges waivers other s w).mpr ⟨hit,diff⟩)
  · intro same
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w mem
    obtain ⟨hit,diff⟩ := (p.mem_waiverChanges waivers other s w).mp mem
    exact diff (same w hit)

private theorem auditStep_congr (other : List (MountWaiver I K R))
    (s : S) (a : A) (out : Change S E)
    (before : (p.withWaivers waivers).audit s = (p.withWaivers other).audit s)
    (after : (p.withWaivers waivers).audit out.state = (p.withWaivers other).audit out.state) :
    (p.withWaivers waivers).auditStep s a out = (p.withWaivers other).auditStep s a out := by
  simp only [audit,withWaivers] at before after
  simp only [auditStep,withWaivers,Assembly.auditChange,before,after]
  rfl

/-- The shared list also preserves all transition issues between reviewed
states, including comparisons that run only after both endpoint audits pass. -/
theorem SurveySpec.auditStep_eq {p : MountPlan S A E I K D R C}
    {waivers active : List (MountWaiver I K R)} {scope : S → Prop}
    {rows : List (S × WaiverReview I K R)}
    (ok : p.SurveySpec waivers scope (.reviewed rows active))
    (s : S) (a : A) (out : Change S E) (src : scope s) (dst : scope out.state) :
    (p.withWaivers waivers).auditStep s a out = (p.withWaivers active).auditStep s a out := by
  have same := ok.2.2.2.2.1
  exact p.auditStep_congr waivers active s a out (same s src) (same out.state dst)

variable [DecidableEq S] [Hashable S] (game : System S A E)

/-- Survey the certified set of reachable states, preserving the distinction
between exhaustive coverage and a search through the input limit. -/
def reviewReachable (actions : List A) (limit : Nat) :=
  (game.checkedStates actions limit).map (p.reviewWaivers waivers)

theorem reviewReachable_spec (actions : List A) (limit : Nat) :
    StateReport.Spec limit (fun bound => p.SurveySpec waivers (game.ReachedBy actions bound))
      (p.reviewReachable waivers game actions limit) := by
  apply StateReport.Spec.map (game.checkedStates_sound actions limit)
  exact fun _ states covers => p.reviewWaivers_spec waivers states covers

/-- Keep the coverage result and the shared exceptions without storing review rows. -/
def activeReachable (actions : List A) (limit : Nat) :=
  (game.checkedStates actions limit).map (p.activeWaivers waivers)

theorem activeReachable_eq (actions : List A) (limit : Nat) :
    p.activeReachable waivers game actions limit =
      (p.reviewReachable waivers game actions limit).map WaiverSurvey.summary := by
  unfold activeReachable reviewReachable
  cases game.checkedStates actions limit <;> simp [StateReport.map,activeWaivers_eq]

variable [DecidableEq A]

/-- Find a shortest input sequence on which replacing the exception list
changes the state audit, even if both versions still report other errors. -/
def findWaiverChange (other : List (MountWaiver I K R)) (actions : List A) (limit : Nat) :=
  let delta := changed waivers other
  if delta.isEmpty then .unreachable
  else game.findRoute actions limit fun s =>
    let issues := p.audit s
    !(delta.filter fun w => issues.contains w.rejection).isEmpty

theorem findWaiverChange_spec (other : List (MountWaiver I K R)) (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, game.replay path = some out ∧
        (p.withWaivers waivers).audit out.state ≠ (p.withWaivers other).audit out.state)
      limit (p.findWaiverChange waivers game other actions limit) := by
  unfold findWaiverChange
  dsimp only
  split
  · rename_i empty
    intro path hit
    obtain ⟨_,out,_,diff⟩ := hit
    exact diff ((p.waiverChanges_empty waivers other out.state).mp
      (by simp [waiverChanges,List.isEmpty_iff.mp empty]))
  have cert := game.findRoute_sound (actions := actions) (limit := limit)
    (goal := fun s => !(p.waiverChanges waivers other s).isEmpty) rfl
  apply RouteResult.Spec.transfer cert
  intro path
  simp [System.Reaches,List.isEmpty_eq_false_iff,waiverChanges_empty]

/-- With complete action coverage, an exhaustive negative search preserves
all reachable state audits and every accepted transition report. -/
theorem findWaiverChange_unreachable {other : List (MountWaiver I K R)}
    {actions : List A} {limit : Nat}
    (clear : p.findWaiverChange waivers game other actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions) :
    ∀ s, game.Reachable s →
      (p.withWaivers waivers).audit s = (p.withWaivers other).audit s ∧
      ∀ a out, game.step s a = some out →
        (p.withWaivers waivers).auditStep s a out = (p.withWaivers other).auditStep s a out := by
  have same (s) (seen : game.Reachable s) :
      (p.withWaivers waivers).audit s = (p.withWaivers other).audit s := by
    obtain ⟨path,allowed,events,run⟩ := game.covered_trace covers seen
    have spec := p.findWaiverChange_spec waivers game other actions limit
    rw [clear] at spec
    exact Classical.byContradiction fun diff =>
      spec path ⟨allowed,⟨s,events⟩,run,diff⟩
  intro s seen
  exact ⟨same s seen,fun a out step => p.auditStep_congr waivers other s a out
    (same s seen) (same out.state (.next seen step))⟩

/-- Find a shortest replay ending at a rejection of this exact path, asset and rule. -/
def findWaiverUse (w : MountWaiver I K R) (actions : List A) (limit : Nat) :=
  game.findRoute actions limit fun s => (p.audit s).contains w.rejection

theorem findWaiverUse_spec (w : MountWaiver I K R) (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, game.replay path = some out ∧ w.rejection ∈ p.audit out.state)
      limit (p.findWaiverUse game w actions limit) := by
  have cert := game.findRoute_sound (actions := actions) (limit := limit)
    (goal := fun s => (p.audit s).contains w.rejection) rfl
  apply RouteResult.Spec.transfer cert
  intro path
  simp [System.Reaches]

end MountPlan
end Gamelib
