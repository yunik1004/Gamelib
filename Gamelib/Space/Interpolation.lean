import Gamelib.Space.Zoom

namespace Gamelib.CameraRig

/-- Open interval of normalized time within a camera transition. -/
structure Exposure where
  enter : Rat
  leave : Rat
  lower : 0 ≤ enter
  ordered : enter < leave
  upper : leave ≤ 1
  deriving Repr, DecidableEq

namespace Exposure

def During (span : Exposure) (t : Rat) := span.enter < t ∧ t < span.leave

def witness (span : Exposure) := (span.enter + span.leave) / 2

theorem during_witness (span : Exposure) : span.During span.witness := by
  have pos : (0 : Rat) < 2 := by decide
  have h := span.ordered
  simp only [During,witness,Rat.lt_div_iff pos,Rat.div_lt_iff pos]
  grind

private def restrict (s : Exposure) (a b : Rat) : Option Exposure :=
  if h : a < b then
    let start := max s.enter (-a / (b-a))
    if ok : start < s.leave then
      some ⟨start,s.leave,by have := s.lower; unfold start; grind,ok,s.upper⟩
    else none
  else if h : b < a then
    let stop := min s.leave (a / (a-b))
    if ok : s.enter < stop then
      some ⟨s.enter,stop,s.lower,ok,by have := s.upper; unfold stop; grind⟩
    else none
  else if 0 < a then some s else none

private theorem restrict_iff (s : Exposure) (a b t : Rat) :
    (∃ r, s.restrict a b = some r ∧ r.During t) ↔
      s.During t ∧ 0 < a + t*(b-a) := by
  unfold restrict
  split
  · have pos : 0 < b-a := by grind
    have eq : -a / (b-a) < t ↔ 0 < a + t*(b-a) := by rw [Rat.div_lt_iff pos]; grind
    dsimp only
    split <;> simp [During] <;> grind
  · split
    · have pos : 0 < a-b := by grind
      have eq : t < a / (a-b) ↔ 0 < a + t*(b-a) := by rw [Rat.lt_div_iff pos]; grind
      dsimp only
      split <;> simp [During] <;> grind
    · have e : b = a := by grind
      subst b
      split <;> simp [During] <;> grind

private def solve (s : Exposure) : List (Rat × Rat) → Option Exposure
  | [] => some s
  | (a,b)::rest => (s.restrict a b).bind fun r => solve r rest

private theorem solve_iff (s : Exposure) (gaps : List (Rat × Rat)) (t : Rat) :
    (∃ r, s.solve gaps = some r ∧ r.During t) ↔
      s.During t ∧ ∀ g ∈ gaps, 0 < g.1 + t*(g.2-g.1) := by
  induction gaps generalizing s with
  | nil => simp [solve]
  | cons g gs ih =>
    obtain ⟨a,b⟩ := g
    have step := restrict_iff s a b t
    cases h : s.restrict a b with
    | none => simp [solve,h] at step ⊢; grind
    | some r =>
      simp [solve,h] at step ⊢
      rw [ih,step]
      grind

end Exposure

/-- Unrounded screen edges in pixels. Offscreen coordinates may be negative. -/
structure ScreenBox where
  left : Rat
  top : Rat
  right : Rat
  bottom : Rat
  deriving Repr, DecidableEq

def ScreenBox.ofRect (r : Rect) : ScreenBox :=
  ⟨r.x,r.y,r.x+r.width,r.y+r.height⟩

def Shot.projectBox (s : Shot) (world : Rect) : ScreenBox :=
  let project := fun (x offset : Nat) =>
    (((x*s.zoom.pixels : Nat) : Rat) - offset) / s.zoom.units
  ⟨project world.x s.origin.1,project world.y s.origin.2,
    project (world.x+world.width) s.origin.1,project (world.y+world.height) s.origin.2⟩

/-- Positive intersection area excludes empty rectangles and edge contact. -/
def ScreenBox.Overlaps (a b : ScreenBox) : Prop :=
  max a.left b.left < min a.right b.right ∧ max a.top b.top < min a.bottom b.bottom

structure Tween where
  start : ScreenBox
  finish : ScreenBox
  deriving Repr, DecidableEq

namespace Tween

def sample (m : Tween) (t : Rat) : ScreenBox :=
  let lerp := fun (f : ScreenBox → Rat) => f m.start + t*(f m.finish - f m.start)
  ⟨lerp ScreenBox.left,lerp ScreenBox.top,lerp ScreenBox.right,lerp ScreenBox.bottom⟩

@[simp] theorem sample_start (m : Tween) : m.sample 0 = m.start := by
  simp [sample,Rat.add_zero]

@[simp] theorem sample_finish (m : Tween) : m.sample 1 = m.finish := by
  have eq (a b : Rat) : a + 1*(b-a) = b := by grind
  simp only [sample,eq]

private def gap (a b : Tween) (hi lo : ScreenBox → Rat) : Rat × Rat :=
  (hi a.start - lo b.start,hi a.finish - lo b.finish)

private theorem gap_pos (a b : Tween) (hi lo : ScreenBox → Rat) (t : Rat) :
    0 < (gap a b hi lo).1 + t*((gap a b hi lo).2-(gap a b hi lo).1) ↔
      lo b.start + t*(lo b.finish-lo b.start) < hi a.start + t*(hi a.finish-hi a.start) := by
  simp only [gap]
  grind

private def gaps (a b : Tween) :=
  [gap a a ScreenBox.right ScreenBox.left,gap b b ScreenBox.right ScreenBox.left,
   gap a b ScreenBox.right ScreenBox.left,gap b a ScreenBox.right ScreenBox.left,
   gap a a ScreenBox.bottom ScreenBox.top,gap b b ScreenBox.bottom ScreenBox.top,
   gap a b ScreenBox.bottom ScreenBox.top,gap b a ScreenBox.bottom ScreenBox.top]

/-- Clip the transition against each linear inequality for positive area. -/
def overlap (a b : Tween) : Option Exposure :=
  Exposure.solve ⟨0,1,by decide,by decide,by decide⟩ (a.gaps b)

private theorem axis (x y u v : Rat) :
    max x y < min u v ↔ x < u ∧ y < v ∧ y < u ∧ x < v := by grind

theorem overlap_iff (a b : Tween) (t : Rat) :
    (∃ span, a.overlap b = some span ∧ span.During t) ↔
      (0 < t ∧ t < 1) ∧ (a.sample t).Overlaps (b.sample t) := by
  rw [overlap,Exposure.solve_iff]
  simp only [gaps,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,gap_pos,
    Exposure.During,ScreenBox.Overlaps,axis,sample]
  simp only [and_assoc]

end Tween

/-- Interpolate the projected edges of a fixed world rectangle between shots. -/
def Shot.transition (first last : Shot) (world : Rect) : Tween :=
  ⟨first.projectBox world,last.projectBox world⟩

def Tween.fixed (r : Rect) : Tween := ⟨.ofRect r,.ofRect r⟩

@[simp] theorem Tween.sample_fixed (r : Rect) (t : Rat) :
    (Tween.fixed r).sample t = .ofRect r := by
  have eq (x : Rat) : x + t*(x-x) = x := by grind
  simp only [fixed,sample,eq]

structure Obstruction (Id : Type) where
  target : Target Id
  overlay : Rect
  span : Exposure
  deriving Repr, DecidableEq

variable {Id : Type} (first last : Shot) (targets : List (Target Id)) (overlays : List Rect)

/-- Report all occlusions during the open transition, in subject then overlay order. -/
def Shot.obstructions : List (Obstruction Id) :=
  targets.flatMap fun subject =>
    let path := first.transition last subject.world
    overlays.filterMap fun panel =>
      (path.overlap (.fixed panel)).map (Obstruction.mk subject panel)

theorem Shot.mem_obstructions (o : Obstruction Id) :
    o ∈ first.obstructions last targets overlays ↔
      o.target ∈ targets ∧ o.overlay ∈ overlays ∧
      (first.transition last o.target.world).overlap (.fixed o.overlay) = some o.span := by
  cases o
  simp [obstructions,List.mem_flatMap,List.mem_filterMap,Option.map_eq_some_iff,and_assoc,
    and_left_comm,and_comm]

theorem Shot.obstructions_iff (subject : Target Id) (panel : Rect) (t : Rat) :
    (∃ span, ⟨subject,panel,span⟩ ∈ first.obstructions last targets overlays ∧ span.During t) ↔
      subject ∈ targets ∧ panel ∈ overlays ∧ (0 < t ∧ t < 1) ∧
      ((first.transition last subject.world).sample t).Overlaps (.ofRect panel) := by
  simp only [mem_obstructions]
  have h := (first.transition last subject.world).overlap_iff (.fixed panel) t
  rw [Tween.sample_fixed] at h
  rw [← h]
  grind

theorem Shot.obstructions_empty_iff :
    first.obstructions last targets overlays = [] ↔
      ∀ subject ∈ targets, ∀ panel ∈ overlays, ∀ t : Rat, 0 < t → t < 1 →
        ¬((first.transition last subject.world).sample t).Overlaps (.ofRect panel) := by
  constructor
  · intro empty subject m panel n t lo hi hit
    obtain ⟨_,mem,_⟩ := (first.obstructions_iff last targets overlays subject panel t).mpr
      ⟨m,n,⟨lo,hi⟩,hit⟩
    simp [empty] at mem
  · intro clear
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨subject,panel,span⟩ mem
    obtain ⟨m,n,⟨lo,hi⟩,hit⟩ :=
      (first.obstructions_iff last targets overlays subject panel span.witness).mp
        ⟨span,mem,span.during_witness⟩
    exact clear subject m panel n _ lo hi hit

/-- Verify both endpoint placements and HUD clearance between them. -/
def checkTransition (rig : CameraRig) : Bool :=
  first.check rig targets overlays && last.check rig targets overlays &&
    (first.obstructions last targets overlays).isEmpty

theorem checkTransition_iff (rig : CameraRig) :
    rig.checkTransition first last targets overlays ↔
      first.Valid rig targets overlays ∧ last.Valid rig targets overlays ∧
      ∀ subject ∈ targets, ∀ panel ∈ overlays, ∀ t : Rat, 0 < t → t < 1 →
        ¬((first.transition last subject.world).sample t).Overlaps (.ofRect panel) := by
  simp only [checkTransition,Bool.and_eq_true,Shot.check_iff,List.isEmpty_iff,
    Shot.obstructions_empty_iff,and_assoc]

end Gamelib.CameraRig
