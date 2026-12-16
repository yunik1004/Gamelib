import Gamelib.Space.ShakeTransition
import Gamelib.Space.CameraRoute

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
  limits.flatMap fun l =>
    [Side.left,.right,.top,.bottom].filterMap fun side =>
      let gap := gapAt camera plan w first last l side t
      if 0 < gap then some ⟨l,side,gap⟩ else none

theorem mem_excesses (t : Rat) (x : Excess Id) :
    x ∈ excesses camera plan w first last limits t ↔
      x.limit ∈ limits ∧ 0 < x.pixels ∧
      x.pixels = gapAt camera plan w first last x.limit x.side t := by
  have sides (side : Side) : side ∈ [Side.left,.right,.top,.bottom] := by cases side <;> simp
  cases x
  simp only [excesses,List.mem_flatMap,List.mem_filterMap,sides,true_and]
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

/-- Check both settings using the same map, windows, fixed panels and motion limits. -/
def review : Review Id :=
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
    crossings := crossings camera plan w first last targets panels
    breaches := breaches camera plan w first last bounds }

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
  simp only [Review.passed,review,Bool.and_eq_true,List.isEmpty_iff,and_assoc,
    SafeMove,SafeLeg,Shot.check_iff,Shot.obstructions_empty_iff,Option.all_eq_true,decide_eq_true_eq,Option.mem_def,
    issues_empty_iff,crossings_empty_iff,edges_iff,checkBounds_iff]

/-- Two successful reviews cover every schedule of binary setting changes. -/
theorem review_withSettings
    (off : (review camera [] w first last rig targets panels motion).passed)
    (on : (review camera plan w first last rig targets panels motion).passed)
    (initial : Bool) (changes : Timeline Nat Bool) :
    (review camera (withSettings plan initial changes) w first last rig targets panels motion).passed := by
  rw [review_iff] at off on ⊢
  refine ⟨on.1,?_,?_,?_,?_⟩
  · rw [offset_withSettings]
    split
    · exact on.2.1
    · exact off.2.1
  · rw [offset_withSettings]
    split
    · exact on.2.2.1
    · exact off.2.2.1
  · intro target mt panel mp t lo hi
    rw [offset_withSettings]
    split
    · exact on.2.2.2.1 target mt panel mp t lo hi
    · exact off.2.2.2.1 target mt panel mp t lo hi
  · intro l m side t lo hi
    unfold gapAt
    rw [offset_withSettings]
    split
    · exact on.2.2.2.2 l m side t lo hi
    · exact off.2.2.2.2 l m side t lo hi

end Gamelib.CameraShake
