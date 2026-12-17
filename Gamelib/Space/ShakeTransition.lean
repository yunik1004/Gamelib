import Gamelib.Space.Interpolation.Camera
import Gamelib.Space.CameraShake.Offsets
import Gamelib.Space.CameraShake.Visibility
import Gamelib.Space.Interpolation.Timed
import Gamelib.Time.Partition

namespace Gamelib.CameraShake
open CameraRig Motion

/-- The shake hold includes its start. The geometric overlap excludes both edges. -/
structure Crossing (Id : Type) where
  target : Target Id
  panel : Rect
  hold : Window
  enter : Rat
  leave : Rat
  deriving Repr

variable {Id I : Type}

private theorem midpoint (a b x y : Rat) (h : max a x < min b y) :
    let t := (max a x + min b y)/2
    a ≤ t ∧ t < b ∧ x < t ∧ t < y := by
  have pos : (0 : Rat) < 2 := by decide
  have lo : max a x < (max a x + min b y)/2 := by rw [Rat.lt_div_iff pos]; grind
  have hi : (max a x + min b y)/2 < min b y := by rw [Rat.div_lt_iff pos]; grind
  grind

namespace Crossing

def During (c : Crossing Id) (time : Rat) :=
  c.hold.start ≤ time ∧ time < c.hold.stop ∧ c.enter < time ∧ time < c.leave

def lower (c : Crossing Id) := max (c.hold.start : Rat) c.enter
def upper (c : Crossing Id) := min (c.hold.stop : Rat) c.leave
def witness (c : Crossing Id) := (c.lower + c.upper) / 2

theorem witness_spec (c : Crossing Id) (h : c.lower < c.upper) : c.During c.witness :=
  midpoint c.hold.start c.hold.stop c.enter c.leave h

theorem nonempty (c : Crossing Id) (t : Rat) (h : c.During t) : c.lower < c.upper := by
  have := c.hold.ordered
  unfold During at h
  unfold lower upper
  grind

end Crossing

variable (camera : I) [DecidableEq I] (plan : List (Booking I Point))
  (w : Window) (first last : Shot) (targets : List (Target Id)) (panels : List Rect)

def phase (t : Rat) := Tween.phase w t

def stamp (u : Rat) := Tween.stamp w u

private theorem time_iff (t a b : Rat) :
    stamp w a < t ∧ t < stamp w b ↔ a < phase w t ∧ phase w t < b :=
  Tween.stamp_iff w t a b

def path (d : Point) (world : Rect) : Tween :=
  ⟨shifted first d world,shifted last d world⟩

private def candidate (s : Window) (target : Target Id) (panel : Rect) (e : Exposure) :=
  Crossing.mk target panel s (stamp w e.enter) (stamp w e.leave)

namespace Internal

-- Share the indexed lookup and signed sum across every subject and edge of a hold.
def holds : List (Window × Point) :=
  let index := Capacity.index camera plan
  (w.partition (Capacity.boundaries camera plan)).map fun s => (s,mix (index.lookup s.start))

-- Query only the holds reached before the first failure.
def everyHold (ok : Window × Point → Bool) :=
  let index := Capacity.index camera plan
  (w.partition (Capacity.boundaries camera plan)).all fun s => ok (s,mix (index.lookup s.start))

theorem everyHold_eq (ok : Window × Point → Bool) :
    everyHold camera plan w ok = (holds camera plan w).all ok := by
  rw [everyHold,holds,List.all_map]
  rfl

private def crossing? (s : Window) (target : Target Id) (motion : Tween) (panel : Rect) := do
  let e ← motion.overlap (.fixed panel)
  let c := candidate w s target panel e
  if c.lower < c.upper then some c else none

def crossingsFor (h : Window × Point) :=
  targets.flatMap fun target =>
    let motion := path first last h.2 target.world
    panels.filterMap (crossing? w h.1 target motion)

def panelsClear (h : Window × Point) :=
  targets.all fun target =>
    let motion := path first last h.2 target.world
    panels.all fun panel => (crossing? w h.1 target motion panel).isNone

theorem panelsClear_iff (h : Window × Point) :
    panelsClear w first last targets panels h ↔ crossingsFor w first last targets panels h = [] := by
  simp only [panelsClear,crossingsFor,List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff,
    List.all_eq_true,Option.isNone_iff_eq_none]

end Internal

/-- Intersect each continuous HUD crossing with the hold that produced its offset. -/
def crossings :=
  (w.partition (Capacity.boundaries camera plan)).flatMap fun s =>
    Internal.crossingsFor w first last targets panels (s,offset camera plan s.start)

namespace Internal

def collectCrossings :=
  (holds camera plan w).flatMap (crossingsFor w first last targets panels)

@[csimp] theorem crossings_fast : @crossings = @collectCrossings := by
  funext Id I camera inst plan w first last targets panels
  simp only [collectCrossings,holds,List.flatMap_map]
  rfl

end Internal

theorem mem_crossings (c : Crossing Id) :
    c ∈ crossings camera plan w first last targets panels ↔
      c.hold ∈ w.partition (Capacity.boundaries camera plan) ∧ c.target ∈ targets ∧
      c.panel ∈ panels ∧ c.lower < c.upper ∧ ∃ e,
        (path first last (offset camera plan c.hold.start) c.target.world).overlap
          (.fixed c.panel) = some e ∧ c.enter = stamp w e.enter ∧ c.leave = stamp w e.leave := by
  cases c
  simp [crossings,Internal.crossingsFor,Internal.crossing?,List.mem_flatMap,List.mem_filterMap,Option.bind_eq_some_iff,
    candidate]
  grind

private theorem active_real (s : Window) (t : Rat) (ht : 0 ≤ t) :
    s.active t.floor.toNat ↔ s.start ≤ t ∧ t < s.stop := by
  have pos : 0 ≤ t.floor := Rat.le_floor_iff.mpr (by simpa)
  simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
  rw [← Rat.intCast_natCast,← Rat.intCast_natCast (n := s.stop),
    ← Rat.le_floor_iff,← Rat.floor_lt_iff]
  omega

private theorem phase_range (t : Rat) : (w.start : Rat) < t ∧ t < w.stop ↔ 0 < phase w t ∧ phase w t < 1 :=
  Tween.phase_range w t

private theorem stable (t : Rat) (s : Window) (m : s ∈ w.partition (Capacity.boundaries camera plan))
      (on : s.active t.floor.toNat) :
      offset camera plan t.floor.toNat = offset camera plan s.start := by
    unfold offset
    rw [Capacity.activeAt_stable camera plan (Window.partition_stable m on)]

theorem crossings_iff (target : Target Id) (panel : Rect) (t : Rat) :
    (∃ c ∈ crossings camera plan w first last targets panels,
      c.target = target ∧ c.panel = panel ∧ c.During t) ↔
    target ∈ targets ∧ panel ∈ panels ∧ (w.start : Rat) < t ∧ t < w.stop ∧
      ((path first last (offset camera plan t.floor.toNat) target.world).sample
        (phase w t)).Overlaps (.ofRect panel) := by
  have range := phase_range w t
  have stable := stable camera plan w t
  constructor
  · rintro ⟨c,mem,rfl,rfl,h⟩
    obtain ⟨m,mt,mp,_,e,hit,enter,leave⟩ := (mem_crossings ..).mp mem
    obtain ⟨lo,hi,a,b⟩ := h
    have on := (active_real c.hold t (Rat.le_trans Rat.natCast_nonneg lo)).mpr ⟨lo,hi⟩
    rw [enter] at a
    rw [leave] at b
    rw [stable _ m on]
    have z := (Tween.overlap_iff _ _ (phase w t)).mp ⟨e,hit,(time_iff w t _ _).mp ⟨a,b⟩⟩
    rw [Tween.sample_fixed] at z
    exact ⟨mt,mp,(range.mpr z.1).1,(range.mpr z.1).2,z.2⟩
  · rintro ⟨mt,mp,lo,hi,hit⟩
    have pos := Rat.le_trans Rat.natCast_nonneg (Rat.le_of_lt lo)
    obtain ⟨s,m,on⟩ := (w.active_partition (Capacity.boundaries camera plan) _).mp
      ((active_real w t pos).mpr ⟨Rat.le_of_lt lo,hi⟩)
    rw [stable _ m on,← Tween.sample_fixed panel (phase w t)] at hit
    obtain ⟨e,he,during⟩ := (Tween.overlap_iff ..).mpr ⟨range.mp ⟨lo,hi⟩,hit⟩
    have hs := (active_real s t pos).mp on
    have d : (candidate w s target panel e).During t :=
      ⟨hs.1,hs.2,(time_iff w t _ _).mpr during⟩
    exact ⟨_,(mem_crossings ..).mpr ⟨m,mt,mp,Crossing.nonempty _ t d,e,he,rfl,rfl⟩,rfl,rfl,d⟩

theorem path_sample (d : Point) (world : Rect) (u : Rat) :
    (path first last d world).sample u =
      let b := (first.transition last world).sample u
      ⟨b.left + d.1,b.top + d.2,b.right + d.1,b.bottom + d.2⟩ := by
  simp only [path,Shot.transition,Tween.sample,shifted,ScreenBox.mk.injEq]
  grind

theorem crossings_empty_iff :
    crossings camera plan w first last targets panels = [] ↔
      ∀ target ∈ targets, ∀ panel ∈ panels, ∀ t : Rat, (w.start : Rat) < t → t < w.stop →
        ¬((path first last (offset camera plan t.floor.toNat) target.world).sample
          (phase w t)).Overlaps (.ofRect panel) := by
  constructor
  · intro empty target mt panel mp t lo hi hit
    obtain ⟨c,m,_⟩ := (crossings_iff ..).mpr ⟨mt,mp,lo,hi,hit⟩
    simp [empty] at m
  · intro clear
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c m
    have during := c.witness_spec ((mem_crossings ..).mp m).2.2.2.1
    obtain ⟨mt,mp,lo,hi,hit⟩ :=
      (crossings_iff camera plan w first last targets panels c.target c.panel c.witness).mp
        ⟨c,m,rfl,rfl,during⟩
    exact clear _ mt _ mp _ lo hi hit

/-- A projected map must cover the screen. A projected subject must fit its window. -/
inductive Limit (Id : Type) where
  | map (rig : CameraRig)
  | subject (target : Target Id)
  deriving Repr, DecidableEq

inductive Side where
  | left | right | top | bottom
  deriving Repr, DecidableEq

def Side.gap (side : Side) (outer inner : ScreenBox) : Rat :=
  match side with
  | .left => outer.left - inner.left
  | .right => inner.right - outer.right
  | .top => outer.top - inner.top
  | .bottom => inner.bottom - outer.bottom

def Limit.world : Limit Id → Rect
  | .map rig => rig.bounds
  | .subject target => target.world

/-- A positive value measures how many screen pixels cross the specified edge. -/
def Limit.gap (limit : Limit Id) (side : Side) (box : ScreenBox) :=
  match limit with
  | .map rig => side.gap box (.ofRect rig.screen)
  | .subject target => side.gap (.ofRect target.window) box

private theorem gap_sample (limit : Limit Id) (side : Side) (p : Tween) (t : Rat) :
    limit.gap side (p.sample t) =
      limit.gap side p.start + t*(limit.gap side p.finish - limit.gap side p.start) := by
  cases limit <;> cases side <;> simp only [Limit.gap,Side.gap,Tween.sample] <;> grind

structure Breach (Id : Type) where
  limit : Limit Id
  side : Side
  hold : Window
  enter : Rat
  leave : Rat
  deriving Repr

namespace Breach

def During (b : Breach Id) (t : Rat) :=
  b.hold.start ≤ t ∧ t < b.hold.stop ∧ b.enter < t ∧ t < b.leave

def lower (b : Breach Id) := max (b.hold.start : Rat) b.enter
def upper (b : Breach Id) := min (b.hold.stop : Rat) b.leave
def witness (b : Breach Id) := (b.lower + b.upper) / 2

theorem witness_spec (b : Breach Id) (h : b.lower < b.upper) : b.During b.witness :=
  midpoint b.hold.start b.hold.stop b.enter b.leave h

end Breach

variable (limits : List (Limit Id))

private def violation (s : Window) (l : Limit Id) (side : Side) :=
  let p := path first last (offset camera plan s.start) l.world
  Exposure.positive (l.gap side p.start) (l.gap side p.finish)

namespace Internal

private def breach? (s : Window) (l : Limit Id) (motion : Tween) (side : Side) := do
  let e ← Exposure.positive (l.gap side motion.start) (l.gap side motion.finish)
  let b := Breach.mk l side s (stamp w e.enter) (stamp w e.leave)
  if b.lower < b.upper then some b else none

def breachesFor (h : Window × Point) :=
  limits.flatMap fun l =>
    let motion := path first last h.2 l.world
    [Side.left,.right,.top,.bottom].filterMap (breach? w h.1 l motion)

def edgesClear (h : Window × Point) :=
  limits.all fun l =>
    let motion := path first last h.2 l.world
    [Side.left,.right,.top,.bottom].all fun side => (breach? w h.1 l motion side).isNone

theorem edgesClear_iff (h : Window × Point) :
    edgesClear w first last limits h ↔ breachesFor w first last limits h = [] := by
  simp only [edgesClear,breachesFor,List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff,
    List.all_eq_true,Option.isNone_iff_eq_none]

end Internal

/-- Report strict edge violations in the open transition, split at changes in shake. -/
def breaches :=
  (w.partition (Capacity.boundaries camera plan)).flatMap fun s =>
    Internal.breachesFor w first last limits (s,offset camera plan s.start)

namespace Internal

def collectBreaches :=
  (holds camera plan w).flatMap (breachesFor w first last limits)

@[csimp] theorem breaches_fast : @breaches = @collectBreaches := by
  funext Id I camera inst plan w first last limits
  simp only [collectBreaches,holds,List.flatMap_map]
  rfl

end Internal

private theorem mem_breaches (b : Breach Id) :
    b ∈ breaches camera plan w first last limits ↔
      b.hold ∈ w.partition (Capacity.boundaries camera plan) ∧ b.limit ∈ limits ∧
      b.lower < b.upper ∧ ∃ e,
        violation camera plan first last b.hold b.limit b.side = some e ∧
        b.enter = stamp w e.enter ∧ b.leave = stamp w e.leave := by
  have sides (side : Side) : side ∈ [Side.left,.right,.top,.bottom] := by cases side <;> simp
  cases b
  simp only [breaches,Internal.breachesFor,Internal.breach?,List.mem_flatMap,List.mem_filterMap,sides,
    true_and]
  simp [Option.bind_eq_some_iff,violation]
  grind

def gapAt (l : Limit Id) (side : Side) (t : Rat) :=
  l.gap side ((path first last (offset camera plan t.floor.toNat) l.world).sample (phase w t))

theorem breaches_iff (l : Limit Id) (side : Side) (t : Rat) :
    (∃ b ∈ breaches camera plan w first last limits,
      b.limit = l ∧ b.side = side ∧ b.During t) ↔
      l ∈ limits ∧ (w.start : Rat) < t ∧ t < w.stop ∧
        0 < gapAt camera plan w first last l side t := by
  unfold gapAt
  rw [gap_sample]
  constructor
  · rintro ⟨b,mem,rfl,rfl,h⟩
    obtain ⟨m,ml,_,e,hit,enter,leave⟩ := (mem_breaches ..).mp mem
    obtain ⟨lo,hi,a,c⟩ := h
    have on := (active_real b.hold t (Rat.le_trans Rat.natCast_nonneg lo)).mpr ⟨lo,hi⟩
    rw [enter] at a
    rw [leave] at c
    rw [stable camera plan w t _ m on]
    unfold violation at hit
    have z := (Exposure.positive_iff _ _ (phase w t)).mp ⟨e,hit,(time_iff w t _ _).mp ⟨a,c⟩⟩
    have r := (phase_range w t).mpr z.1
    exact ⟨ml,r.1,r.2,z.2⟩
  · rintro ⟨ml,lo,hi,hit⟩
    have pos := Rat.le_trans Rat.natCast_nonneg (Rat.le_of_lt lo)
    obtain ⟨s,m,on⟩ := (w.active_partition (Capacity.boundaries camera plan) _).mp
      ((active_real w t pos).mpr ⟨Rat.le_of_lt lo,hi⟩)
    rw [stable camera plan w t _ m on] at hit
    obtain ⟨e,he,during⟩ := (Exposure.positive_iff ..).mpr ⟨(phase_range w t).mp ⟨lo,hi⟩,hit⟩
    have hs := (active_real s t pos).mp on
    let b := Breach.mk l side s (stamp w e.enter) (stamp w e.leave)
    have d : b.During t := ⟨hs.1,hs.2,(time_iff w t _ _).mpr during⟩
    have ne : b.lower < b.upper := by
      unfold Breach.During at d
      unfold Breach.lower Breach.upper
      grind
    exact ⟨b,(mem_breaches ..).mpr ⟨m,ml,ne,e,he,rfl,rfl⟩,rfl,rfl,d⟩

theorem breach_witness {b : Breach Id} (m : b ∈ breaches camera plan w first last limits) :
    b.During b.witness :=
  b.witness_spec ((mem_breaches ..).mp m).2.2.1

theorem breaches_empty_iff :
    breaches camera plan w first last limits = [] ↔
      ∀ l ∈ limits, ∀ side, ∀ t : Rat, (w.start : Rat) < t → t < w.stop →
        gapAt camera plan w first last l side t ≤ 0 := by
  constructor
  · intro empty l ml side t lo hi
    apply Rat.not_lt.mp
    intro hit
    obtain ⟨b,m,_⟩ := (breaches_iff ..).mpr ⟨ml,lo,hi,hit⟩
    simp [empty] at m
  · intro clear
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b m
    obtain ⟨ml,lo,hi,hit⟩ :=
      (breaches_iff camera plan w first last limits b.limit b.side b.witness).mp
        ⟨b,m,rfl,rfl,breach_witness _ _ _ _ _ _ m⟩
    exact Rat.not_lt.mpr (clear _ ml _ _ lo hi) hit


/-- Include both endpoint offsets, even when a new hold begins at the final tick. -/
def checkBounds :=
  (breaches camera plan w first last limits).isEmpty &&
    limits.all fun l => [Side.left,.right,.top,.bottom].all fun side =>
      gapAt camera plan w first last l side w.start ≤ 0 &&
      gapAt camera plan w first last l side w.stop ≤ 0

namespace Internal

-- A hold ending at the stop tick cannot supply the final endpoint's offset.
def withinAt (t : Rat) :=
  let d := offset camera plan t.floor.toNat
  let u := phase w t
  limits.all fun l =>
    let box := (path first last d l.world).sample u
    [Side.left,.right,.top,.bottom].all fun side => l.gap side box ≤ 0

theorem withinAt_iff (t : Rat) :
    withinAt camera plan w first last limits t ↔
      ∀ l ∈ limits, ∀ side, gapAt camera plan w first last l side t ≤ 0 := by
  have sides (side : Side) : side ∈ [Side.left,.right,.top,.bottom] := by cases side <;> simp
  simp only [withinAt,List.all_eq_true,sides,forall_const,decide_eq_true_eq,gapAt]

private def boundsFast :=
  withinAt camera plan w first last limits w.start &&
  withinAt camera plan w first last limits w.stop &&
  everyHold camera plan w (edgesClear w first last limits)

@[csimp] private theorem checkBounds_fast : @checkBounds = @boundsFast := by
  funext Id I camera inst plan w first last limits
  apply Bool.eq_iff_iff.mpr
  have sides (side : Side) : side ∈ [Side.left,.right,.top,.bottom] := by cases side <;> simp
  simp only [boundsFast,everyHold_eq,checkBounds,Bool.and_eq_true,List.isEmpty_iff,breaches_fast,
    collectBreaches,List.flatMap_eq_nil_iff,withinAt_iff,List.all_eq_true,edgesClear_iff,
    sides,forall_const,decide_eq_true_eq,forall_and]
  exact and_comm

end Internal

theorem checkBounds_iff :
    checkBounds camera plan w first last limits ↔
      ∀ l ∈ limits, ∀ side, ∀ t : Rat, (w.start : Rat) ≤ t → t ≤ w.stop →
        gapAt camera plan w first last l side t ≤ 0 := by
  have sides (side : Side) : side ∈ [Side.left,.right,.top,.bottom] := by cases side <;> simp
  simp only [checkBounds,Bool.and_eq_true,List.isEmpty_iff,breaches_empty_iff,List.all_eq_true,
    sides,forall_const,decide_eq_true_eq]
  have order := Rat.natCast_lt_natCast.mpr w.ordered
  constructor
  · rintro ⟨inside,ends⟩ l m side t lo hi
    have := ends l m side
    by_cases a : t = w.start
    · exact a.symm ▸ this.1
    by_cases b : t = w.stop
    · exact b.symm ▸ this.2
    exact inside l m side t (by grind) (by grind)
  · intro h
    exact ⟨fun l m side t lo hi => h l m side t (Rat.le_of_lt lo) (Rat.le_of_lt hi),
      fun l m side => ⟨h l m side _ (by grind) (by grind),h l m side _ (by grind) (by grind)⟩⟩

end Gamelib.CameraShake
