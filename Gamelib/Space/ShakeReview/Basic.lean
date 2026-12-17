import Gamelib.Space.CameraRoute.Check
import Gamelib.Space.ShakeTransition

/-! Check one camera move with shake enabled and disabled. -/

namespace Gamelib.CameraShake
open CameraRig Motion

variable {Id I : Type}

/-- One edge outside its limit at an endpoint, measured in screen pixels. -/
structure Excess (Id : Type) where
  limit : Limit Id
  side : Side
  pixels : Rat
  deriving Repr, DecidableEq

structure Endpoint (Id : Type) where
  baseValid : Bool
  issues : List (Issue Id)
  excesses : List (Excess Id)
  deriving Repr, DecidableEq

structure Review (Id : Type) where
  panOK : Bool
  zoomOK : Bool
  start : Endpoint Id
  finish : Endpoint Id
  baseObstructions : List (Obstruction Id)
  crossings : List (Crossing Id)
  breaches : List (Breach Id)
  deriving Repr

/-- Both the unshaken and shaken versions must pass. -/
def Review.passed (r : Review Id) :=
  r.panOK && r.zoomOK && r.start.baseValid && r.finish.baseValid &&
  r.baseObstructions.isEmpty && r.start.issues.isEmpty && r.finish.issues.isEmpty &&
  r.crossings.isEmpty && r.breaches.isEmpty && r.start.excesses.isEmpty && r.finish.excesses.isEmpty

variable (camera : I) [DecidableEq I] (plan : List (Booking I Point))
  (w : Window) (first last : Shot) (limits : List (Limit Id))

def excesses (t : Rat) : List (Excess Id) :=
  let d := offset camera plan t.floor.toNat
  let u := phase w t
  limits.flatMap fun l =>
    let box := (path first last d l.world).sample u
    [Side.left,.right,.top,.bottom].filterMap fun side =>
      let gap := l.gap side box
      if 0 < gap then some ⟨l,side,gap⟩ else none

theorem mem_excesses (t : Rat) (x : Excess Id) :
    x ∈ excesses camera plan w first last limits t ↔
      x.limit ∈ limits ∧ 0 < x.pixels ∧
      x.pixels = gapAt camera plan w first last x.limit x.side t := by
  have sides (side : Side) : side ∈ [Side.left,.right,.top,.bottom] := by cases side <;> simp
  cases x
  simp only [excesses,gapAt,List.mem_flatMap,List.mem_filterMap,sides,true_and]
  simp
  grind

theorem excesses_empty_iff (t : Rat) :
    excesses camera plan w first last limits t = [] ↔
      ∀ l ∈ limits, ∀ side, gapAt camera plan w first last l side t ≤ 0 := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h l m side
    exact Rat.not_lt.mp fun pos => h ⟨l,side,_⟩ ((mem_excesses ..).mpr ⟨m,pos,rfl⟩)
  · intro h x m
    obtain ⟨ml,pos,e⟩ := (mem_excesses ..).mp m
    rw [e] at pos
    exact Rat.not_lt.mpr (h _ ml _) pos

variable (rig : CameraRig) (targets : List (Target Id)) (panels : List Rect)
  (motion : CameraLimits)

private def assemble (hits : List (Crossing Id)) (edges : List (Breach Id)) : Review Id :=
  let bounds := Limit.map rig :: targets.map Limit.subject
  let endpoint := fun (s : Shot) (t : Nat) =>
    Endpoint.mk (s.check rig targets panels)
      (issues s targets panels (offset camera plan t))
      (excesses camera plan w first last bounds t)
  { panOK := motion.pan.all (fun d => first.panDistance last ≤ d)
    zoomOK := motion.zoomChange.all (fun d => last.zoom.distance first.zoom.value ≤ d)
    start := endpoint first w.start
    finish := endpoint last w.stop
    baseObstructions := first.obstructions last targets panels
    crossings := hits
    breaches := edges }

/-- Check both settings using the same map, windows, fixed panels and motion limits. -/
def review : Review Id :=
  assemble camera plan w first last rig targets panels motion
    (crossings camera plan w first last targets panels)
    (breaches camera plan w first last (Limit.map rig :: targets.map Limit.subject))

open Internal in
private def reviewFast :=
  let spans := holds camera plan w
  let bounds := Limit.map rig :: targets.map Limit.subject
  assemble camera plan w first last rig targets panels motion
    (spans.flatMap (crossingsFor w first last targets panels))
    (spans.flatMap (breachesFor w first last bounds))

@[csimp] private theorem review_fast : @review = @reviewFast := by
  funext Id I camera inst plan w first last rig targets panels motion
  rw [review,Internal.crossings_fast,Internal.breaches_fast]
  rfl

def SafeMove : Prop :=
  rig.SafeLeg targets panels motion first last ∧
  Clear first targets panels (offset camera plan w.start) ∧
  Clear last targets panels (offset camera plan w.stop) ∧
  (∀ target ∈ targets, ∀ panel ∈ panels, ∀ t : Rat, (w.start : Rat) < t → t < w.stop →
    ¬((path first last (offset camera plan t.floor.toNat) target.world).sample
      (phase w t)).Overlaps (.ofRect panel)) ∧
  ∀ l ∈ Limit.map rig :: targets.map Limit.subject, ∀ side, ∀ t : Rat,
    (w.start : Rat) ≤ t → t ≤ w.stop → gapAt camera plan w first last l side t ≤ 0

private theorem edges_iff :
    (breaches camera plan w first last limits = [] ∧
      excesses camera plan w first last limits w.start = [] ∧
      excesses camera plan w first last limits w.stop = []) ↔
    checkBounds camera plan w first last limits := by
  have sides (side : Side) : side ∈ [Side.left,.right,.top,.bottom] := by cases side <;> simp
  simp only [checkBounds,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,sides,
    forall_const,decide_eq_true_eq,excesses_empty_iff,forall_and]

theorem review_iff :
    (review camera plan w first last rig targets panels motion).passed ↔
      SafeMove camera plan w first last rig targets panels motion := by
  simp only [Review.passed,review,assemble,Bool.and_eq_true,List.isEmpty_iff,and_assoc,
    SafeMove,SafeLeg,Shot.check_iff,Shot.obstructions_empty_iff,Option.all_eq_true,decide_eq_true_eq,Option.mem_def,
    issues_empty_iff,crossings_empty_iff,edges_iff,checkBounds_iff]

open Internal in
/-- Check both settings without collecting diagnostics. Test the base leg and
the two endpoints before checking the interior of each shake hold. -/
def checkMove :=
  let bounds := Limit.map rig :: targets.map Limit.subject
  rig.checkLeg targets panels motion first last &&
  isClear first targets panels (offset camera plan w.start) &&
  isClear last targets panels (offset camera plan w.stop) &&
  withinAt camera plan w first last bounds w.start &&
  withinAt camera plan w first last bounds w.stop &&
  everyHold camera plan w fun h =>
    panelsClear w first last targets panels h && edgesClear w first last bounds h

open Internal in
theorem checkMove_eq :
    checkMove camera plan w first last rig targets panels motion =
      (review camera plan w first last rig targets panels motion).passed := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkMove,everyHold_eq,checkLeg,checkTransition,Review.passed,review,assemble,Bool.and_eq_true,
    isClear_eq,List.isEmpty_iff,withinAt_iff,excesses_empty_iff,crossings_fast,breaches_fast,
    collectCrossings,collectBreaches,List.flatMap_eq_nil_iff,List.all_eq_true,
    panelsClear_iff,edgesClear_iff,forall_and,and_assoc]
  grind

theorem checkMove_iff :
    checkMove camera plan w first last rig targets panels motion ↔
      SafeMove camera plan w first last rig targets panels motion := by
  rw [checkMove_eq,review_iff]

end Gamelib.CameraShake
