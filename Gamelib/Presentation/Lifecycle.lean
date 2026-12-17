import Gamelib.Core.Foundation.Checks
import Gamelib.Simulation.Dynamics.Inspection
import Gamelib.Core.History
import Gamelib.Presentation.Playback
import Gamelib.Logic.Contract
import Gamelib.Space.Transitions
import Gamelib.Presentation.Assembly.Basic
import Gamelib.Presentation.Feedback.Catalog
import Gamelib.Presentation.Feedback.CatalogIndex

namespace Gamelib

/-- Locate a visual component by its mounting path and check its material and color together. -/
def Assembly.appearance {I K G M C : Type} [DecidableEq I] [DecidableEq K]
    [DecidableEq M] [DecidableEq C] (scene : Assembly I K (Visual G M C))
    (root : I) (path : List K) (material : M) (color : C) :=
  scene.needs root path fun v => v.material == material && v.color == color

/-- State-dependent persistent tracks and one-shot transition cues. -/
structure Presentation (S A C I : Type) where
  catalog : Catalog I C
  active : S → List (Track C I)
  cues : S → A → S → List (Track C I) := fun _ _ _ => []

namespace Catalog
variable {C I : Type} [DecidableEq C] [DecidableEq I] (catalog : Catalog I C)

private def missingWith (lookup : I → C → Option BindingIssue)
    (required : List C) (tracks : List (Track C I)) : List C :=
  required.eraseDups.filter fun ch =>
    !tracks.any (fun x => x.channel == ch && (lookup x.asset ch).isNone)

/-- Required channels without a uniquely bound cue, in first request order. -/
def missingChannels (required : List C) (tracks : List (Track C I)) : List C :=
  missingWith catalog.issue required tracks

theorem mem_missingChannels (required : List C) (tracks : List (Track C I)) (ch : C) :
    ch ∈ catalog.missingChannels required tracks ↔ ch ∈ required ∧
      ¬ ∃ x ∈ tracks, x.channel = ch ∧ catalog.issue x.asset ch = none := by
  simp [missingChannels,missingWith]

end Catalog

namespace Presentation
variable {S A C I : Type} [DecidableEq C] [DecidableEq I] (p : Presentation S A C I)

/-- Score a scene before any commands run. Duplicate tracks invalidate the measurement. -/
def stateLoad (cost : Track C I → Nat) (s : S) :=
  Playback.load cost (p.active s) (p.active s) []

/-- Measure the actual commands against the declared persistent tracks at both endpoints. -/
def stepLoad (cost : Track C I → Nat) (s : S) (_ : A) (out : Change S (Playback C I)) :=
  Playback.load cost (p.active s) (p.active out.state) out.signals

/-- Inspect the final transition of a witness path, or the initial tracks for an empty path.
A rejected input returns none. Earlier commands are outside this check. -/
def explainLoad (game : System S A (Playback C I)) (cost : Track C I → Nat) (path : List A) :=
  game.inspectLast (Playback.explain cost (p.active game.initial) (p.active game.initial) [])
    (fun s _ out => Playback.explain cost (p.active s) (p.active out.state) out.signals) path

theorem explainLoad_summary (game : System S A (Playback C I)) (cost : Track C I → Nat)
    (path : List A) :
    (p.explainLoad game cost path).map Playback.summary =
      game.inspectLast (p.stateLoad cost game.initial) (p.stepLoad cost) path := by
  simp [explainLoad,System.inspectLast_map,Playback.explain_load,stateLoad]
  rfl

/-- Retain shared tracks, stop obsolete ones before starting replacements, then play cues. -/
def expected (s : S) (a : A) (t : S) : List (Playback C I) :=
  Playback.transition (p.active s) (p.active t) (p.cues s a t)

/-- Where the design refers to a track during a transition. -/
inductive Stage where
  | before | after | cue
  deriving Repr, DecidableEq

/-- A duplicate persistent track, an invalid catalog binding or the first command difference. -/
inductive Issue (C I : Type) where
  | duplicate (stage : Stage) (track : Track C I)
  | binding (stage : Stage) (track : Track C I) (reason : BindingIssue)
  | command (diff : TraceDiff (Playback C I))
  deriving Repr, DecidableEq

private def duplicate (stage : Stage) (tracks : List (Track C I)) : List (Issue C I) :=
  ((tracks.find? fun t => tracks.count t > 1).map (Issue.duplicate stage)).toList

private theorem duplicate_eq_nil (stage : Stage) (tracks : List (Track C I)) :
    duplicate stage tracks = [] ↔ tracks.Nodup := by
  simp only [duplicate, Option.toList_eq_nil_iff, Option.map_eq_none_iff,
    List.find?_eq_none, decide_eq_true_eq, Nat.not_lt, List.nodup_iff_count]
  constructor
  · intro h t
    by_cases mem : t ∈ tracks
    · exact h t mem
    · simp [List.count_eq_zero.mpr mem]
  · exact fun h t _ => h t

/-- Shared presentation checks. Prepare once per design when checking multiple steps. -/
structure Checks (S A C I : Type) where
  private mk ::
  private active : S → List (Track C I)
  private cues : S → A → S → List (Track C I)
  private lookup : I → C → Option BindingIssue

/-- Scan the original catalog on each lookup. -/
def direct : Checks S A C I := ⟨p.active,p.cues,p.catalog.issue⟩

/-- Index the catalog by asset ID. Keep duplicate entries for ambiguity diagnostics. -/
def prepare [Ord I] : Checks S A C I := ⟨p.active,p.cues,p.catalog.prepare.issue⟩

/-- All checks agree, including the order and multiplicity of issues. -/
theorem prepare_eq [Ord I] [Std.TransOrd I] [Std.LawfulEqOrd I] :
    p.prepare = p.direct := by
  rw [prepare,Catalog.prepare_eq]
  rfl

namespace Checks
variable (ctx : Checks S A C I)

def ready (s : S) (a : A) (t : S) : Bool :=
  let before := ctx.active s
  let after := ctx.active t
  decide before.Nodup && decide after.Nodup &&
    (before ++ after ++ ctx.cues s a t).all fun x => (ctx.lookup x.asset x.channel).isNone

/-- Check one-shot channels in the design for the transition that actually ran. -/
def plannedGaps {E : Type} (required : Edge S A → List C) (s : S) (a : A)
    (out : Change S E) : List C :=
  Catalog.missingWith ctx.lookup (required ⟨s,a,out.state⟩) (ctx.cues s a out.state)

/-- Check one-shot commands emitted by this step. Starts and stops never count as cues. -/
def playbackGaps (required : Edge S A → List C) (s : S) (a : A)
    (out : Change S (Playback C I)) : List C :=
  Catalog.missingWith ctx.lookup (required ⟨s,a,out.state⟩) (out.signals.filterMap fun
    | .once track => some track
    | _ => none)

/-- Check the one-shot channels required by each declared transition, including unplayed edges. -/
def missingCues (edges : Transitions S A) (required : Edge S A → List C) :=
  edges.filterMap fun e =>
    let planned := ctx.cues e.source e.action e.target
    let missing := Catalog.missingWith ctx.lookup (required e) planned
    if missing.isEmpty then none else some (e,missing)

def contract (label : String) : Contract S A (Playback C I) :=
  ⟨label,fun s a out => ctx.ready s a out.state &&
    out.signals == Playback.transition (ctx.active s) (ctx.active out.state) (ctx.cues s a out.state)⟩

private def bindings (stage : Stage) (tracks : List (Track C I)) : List (Issue C I) :=
  tracks.filterMap fun t => (ctx.lookup t.asset t.channel).map (Issue.binding stage t)

/-- Report the earliest track with multiple occurrences at each endpoint, then all invalid bindings in
source, target and cue order. Finish with the first differing command, indexed from zero. -/
def issues (s : S) (a : A) (out : Change S (Playback C I)) : List (Issue C I) :=
  let before := ctx.active s
  let after := ctx.active out.state
  let cues := ctx.cues s a out.state
  let diff := TraceDiff.find (Playback.transition before after cues) out.signals
  duplicate .before before ++ duplicate .after after ++
    ctx.bindings .before before ++ ctx.bindings .after after ++ ctx.bindings .cue cues ++
    (diff.map Issue.command).toList

end Checks

def ready (s : S) (a : A) (t : S) : Bool := p.direct.ready s a t

/-- Check one-shot channels in the design for the transition that actually ran. -/
def plannedGaps {E : Type} (required : Edge S A → List C) (s : S) (a : A)
    (out : Change S E) : List C :=
  p.direct.plannedGaps required s a out

/-- Check one-shot commands emitted by this step. Starts and stops never count as cues. -/
def playbackGaps (required : Edge S A → List C) (s : S) (a : A)
    (out : Change S (Playback C I)) : List C :=
  p.direct.playbackGaps required s a out

/-- When the game emits the expected commands, its channel gaps match the design. -/
theorem playbackGaps_eq_plannedGaps (required : Edge S A → List C) (s : S) (a : A)
    (out : Change S (Playback C I)) (h : out.signals = p.expected s a out.state) :
    p.playbackGaps required s a out = p.plannedGaps required s a out := by
  have skip (xs : List (Track C I)) : xs.filterMap (fun _ => (none : Option (Track C I))) = [] := by simp
  simp [playbackGaps, plannedGaps, Checks.playbackGaps, Checks.plannedGaps, direct, h,
    expected, Playback.transition, List.filterMap_map, Function.comp_def, skip]

/-- Check required channels on every declared edge, including unreachable ones. -/
def missingCues (edges : Transitions S A) (required : Edge S A → List C) :=
  p.direct.missingCues edges required

def contract (label : String) : Contract S A (Playback C I) :=
  p.direct.contract label

theorem contract_iff (label : String) (s : S) (a : A) (out : Change S (Playback C I)) :
    (p.contract label).test s a out = true ↔
      p.ready s a out.state = true ∧ out.signals = p.expected s a out.state := by
  simp [contract,Checks.contract,ready,expected,direct]

/-- Diagnose duplicate tracks, invalid bindings and the first differing command. -/
def issues (s : S) (a : A) (out : Change S (Playback C I)) : List (Issue C I) :=
  p.direct.issues s a out

/-- The report is empty exactly when the presentation contract accepts this step. -/
theorem issues_eq_nil_iff (label : String) (s : S) (a : A) (out : Change S (Playback C I)) :
    p.issues s a out = [] ↔ (p.contract label).test s a out = true := by
  rw [contract_iff]
  unfold ready Checks.ready direct
  simp [issues,Checks.issues,direct,duplicate_eq_nil,Checks.bindings,List.filterMap_eq_nil_iff,
    TraceDiff.find_none_iff,expected,List.all_append,and_assoc]
  intros
  exact eq_comm

theorem command_mem_issues (s : S) (a : A) (out : Change S (Playback C I))
    (diff : TraceDiff (Playback C I)) :
    Issue.command diff ∈ p.issues s a out ↔
      TraceDiff.find (p.expected s a out.state) out.signals = some diff := by
  simp [issues,Checks.issues,direct,duplicate,Checks.bindings,expected,List.mem_filterMap]

/-- All earlier commands agree. A missing side means that command list ended. -/
theorem command_spec {s : S} {a : A} {out : Change S (Playback C I)}
    {diff : TraceDiff (Playback C I)} (h : Issue.command diff ∈ p.issues s a out) :
    let planned := p.expected s a out.state
    planned.take diff.index = out.signals.take diff.index ∧
      planned[diff.index]? = diff.expected ∧ out.signals[diff.index]? = diff.actual ∧
      diff.expected ≠ diff.actual := by
  have spec := TraceDiff.find_spec (p.expected s a out.state) out.signals
  rw [(p.command_mem_issues s a out diff).mp h] at spec
  exact spec

variable (game : System S A (Playback C I)) {rules : List (Contract S A (Playback C I))}
  {label : String}

private theorem monitored {s : S} {active : List (Track C I)} {i : Nat}
    {actions : List A} {out : Change S (Playback C I)}
    (included : p.contract label ∈ rules) (same : active.Perm (p.active s))
    (nd : active.Nodup) (hit : game.monitorFrom rules i s actions = .ok out) :
    ∃ final, Playback.run active out.signals = .ok final ∧
      final.Perm (p.active out.state) := by
  induction actions generalizing s active i out with
  | nil =>
    simp [System.monitorFrom] at hit
    subst out
    exact ⟨active,by rw [Playback.run,ite_eq_left nd]; rfl,same⟩
  | cons a rest ih =>
    cases step : game.step s a with
    | none => simp [System.monitorFrom,step,throw] at hit
    | some c =>
      simp [System.monitorFrom,step] at hit
      split at hit
      · rename_i pass
        obtain ⟨valid,eq⟩ := (p.contract_iff label s a c).mp (pass _ included)
        unfold ready Checks.ready direct at valid
        simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
        obtain ⟨mid,left,live⟩ := Playback.run_transition (p.cues s a c.state)
          same valid.1.1 valid.1.2
        unfold expected at eq
        cases tail : game.monitorFrom rules (i+1) c.state rest with
        | error f => rw [tail] at hit; contradiction
        | ok v =>
          rw [tail] at hit
          change Except.ok _ = Except.ok out at hit
          have hit := Except.ok.inj hit
          subst out
          obtain ⟨final,right,done⟩ := ih live (Playback.run_nodup left) tail
          rw [← eq] at left
          exact ⟨final,Playback.run_append left right,done⟩
      · contradiction

/-- A successful monitored trace leaves exactly the persistent tracks of its final state. -/
theorem monitor_audit {actions : List A} {out : Change S (Playback C I)}
    (included : p.contract label ∈ rules) (initial : (p.active game.initial).Nodup)
    (hit : game.monitor rules actions = .ok out) :
    Playback.audit (p.active game.initial) (p.active out.state) out.signals = none := by
  obtain ⟨final,run,done⟩ := p.monitored game included (List.Perm.refl _) initial hit
  exact (Playback.audit_iff _ _ _).mpr ⟨final,run,done⟩

/-- A contract that holds on every step guarantees playback for every successful replay. -/
theorem contract_replay {actions : List A} {out : Change S (Playback C I)}
    (valid : (p.contract label).requirement.holds game) (initial : (p.active game.initial).Nodup)
    (hit : game.replay actions = some out) :
    Playback.audit (p.active game.initial) (p.active out.state) out.signals = none := by
  have all : ∀ r ∈ [p.contract label], r.requirement.holds game := by simpa using valid
  exact p.monitor_audit game (List.mem_singleton_self _) initial
    (game.monitor_complete _ all hit)

end Presentation
end Gamelib
