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

end Gamelib.MountPlan
