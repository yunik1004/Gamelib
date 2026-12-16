import Gamelib.Core.Quadratic
import Gamelib.Core.Threshold
import Gamelib.Presentation.Placement
import Gamelib.Presentation.Representation
import Gamelib.Time.Schedule

/-! Distance attenuation for point sources and listeners. Gains are linear
multipliers. The transition is affine in squared distance so rational positions
give exact gains. -/

namespace Gamelib

/-- Radii in the same length unit as the source and listener coordinates. -/
structure DistanceGain where
  inner : Rat
  outer : Rat
  nonneg : 0 ≤ inner := by decide +kernel
  ordered : inner < outer := by decide +kernel
  deriving DecidableEq, Repr

namespace DistanceGain

/-- Validate radii supplied at runtime. -/
def check (inner outer : Rat) : Option DistanceGain :=
  if h : 0 ≤ inner ∧ inner < outer then some ⟨inner,outer,h.1,h.2⟩ else none

theorem check_iff (inner outer : Rat) :
    (check inner outer).isSome ↔ 0 ≤ inner ∧ inner < outer := by
  unfold check
  split <;> simp_all

variable (g : DistanceGain)

private theorem width : 0 < g.outer*g.outer - g.inner*g.inner := by
  have := g.ordered
  have := g.nonneg
  have := Rat.mul_pos (show 0 < g.outer-g.inner by grind)
    (show 0 < g.outer+g.inner by grind)
  grind

/-- Full gain through the inner radius and silence at and beyond the outer radius. -/
def atSq (d : Rat) : Rat :=
  max 0 (min 1 ((g.outer*g.outer-d)/(g.outer*g.outer-g.inner*g.inner)))

theorem bounds (d : Rat) : 0 ≤ g.atSq d ∧ g.atSq d ≤ 1 := by
  simp only [atSq,Rat.max_def,Rat.min_def]
  grind

/-- Convert a positive gain requirement up to one into a squared-distance bound. -/
theorem threshold_iff (d level : Rat) (lo : 0 < level) (hi : level ≤ 1) :
    level ≤ g.atSq d ↔ d ≤ g.outer*g.outer-level*(g.outer*g.outer-g.inner*g.inner) := by
  have eq : level ≤ (g.outer*g.outer-d)/(g.outer*g.outer-g.inner*g.inner) ↔
      d ≤ g.outer*g.outer-level*(g.outer*g.outer-g.inner*g.inner) := by
    rw [← Rat.not_lt,Rat.div_lt_iff g.width]
    grind
  rw [← eq]
  simp only [atSq,Rat.max_def,Rat.min_def]
  grind

theorem full_iff (d : Rat) : g.atSq d = 1 ↔ d ≤ g.inner*g.inner := by
  have := g.threshold_iff d 1 (by decide) Rat.le_refl
  have := (g.bounds d).2
  grind

theorem silent_iff (d : Rat) : g.atSq d = 0 ↔ g.outer*g.outer ≤ d := by
  have eq : 0 < (g.outer*g.outer-d)/(g.outer*g.outer-g.inner*g.inner) ↔
      d < g.outer*g.outer := by
    rw [Rat.lt_div_iff g.width,Rat.zero_mul]
    grind
  simp only [atSq,Rat.max_def,Rat.min_def]
  grind

theorem antitone {a b : Rat} (le : a ≤ b) : g.atSq b ≤ g.atSq a := by
  by_cases pos : 0 < g.atSq b
  · have rule := fun d => g.threshold_iff d (g.atSq b) pos (g.bounds b).2
    exact (rule a).mpr (Rat.le_trans le ((rule b).mp Rat.le_refl))
  exact Rat.le_trans (Rat.not_lt.mp pos) (g.bounds a).1

/-- Gain for two points expressed in the same coordinate system. -/
def between (source listener : Vector3) := g.atSq (source-listener).normSq

theorem between_rigid (r : Rigid3) (s l : Vector3) :
    g.between (r.point s) (r.point l) = g.between s l := by
  rw [between,between,Rigid3.distance]

end DistanceGain

/-- Apply distance gain without changing the clip or its bus. -/
def Audio.spatial {C B : Type} (sound : Audio C B Rat) (curve : DistanceGain)
    (source listener : Vector3) : Audio C B Rat :=
  {sound with gain := sound.gain * curve.between source listener}

theorem Audio.spatial_bounds {C B : Type} (sound : Audio C B Rat) (curve : DistanceGain)
    (source listener : Vector3) (nonneg : 0 ≤ sound.gain) :
    0 ≤ (sound.spatial curve source listener).gain ∧
      (sound.spatial curve source listener).gain ≤ sound.gain := by
  obtain ⟨lo,hi⟩ := curve.bounds (source-listener).normSq
  exact ⟨Rat.mul_nonneg nonneg lo,by
    simpa [spatial,DistanceGain.between] using Rat.mul_le_mul_of_nonneg_left hi nonneg⟩

/-- A closed world-space box and the fraction of linear gain retained
when the direct path intersects it. -/
structure AudioBarrier where
  bounds : Box3
  transmission : Rat
  valid : bounds.valid := by decide +kernel
  range : 0 ≤ transmission ∧ transmission ≤ 1 := by decide +kernel
  deriving DecidableEq, Repr

namespace AudioBarrier
variable (walls : List AudioBarrier) (a b : Vector3)

/-- Report one interval per intersected list entry in input order.
Touching an endpoint or grazing a face counts as an intersection. -/
def crossings : List (AudioBarrier × Interval Rat) :=
  walls.filterMap fun w => (w.bounds.clipSegment a b).map (w,·)

theorem crossing_iff (w : AudioBarrier) (t : Rat) :
    (∃ span, (w,span) ∈ crossings walls a b ∧ span.contains t) ↔
      w ∈ walls ∧ 0 ≤ t ∧ t ≤ 1 ∧ w.bounds.ContainsPoint (a.lerp b t) := by
  rw [← Box3.clipSegment_iff]
  simp only [crossings,List.mem_filterMap,Option.map_eq_some_iff,Prod.mk.injEq]
  grind

/-- Apply each intersected barrier once. Repeated entries stack. -/
def transmissionGain : Rat :=
  ((crossings walls a b).map fun x => x.1.transmission).prod

theorem transmission_bounds :
    0 ≤ transmissionGain walls a b ∧ transmissionGain walls a b ≤ 1 := by
  unfold transmissionGain
  induction crossings walls a b with
  | nil => exact ⟨by decide,by decide⟩
  | cons row rest ih =>
    simp only [List.map_cons,List.prod_cons]
    refine ⟨Rat.mul_nonneg row.1.range.1 ih.1,?_⟩
    have h := Rat.mul_le_mul_of_nonneg_right row.1.range.2 ih.1
    rw [Rat.one_mul] at h
    exact Rat.le_trans h ih.2

theorem transmission_cons (w : AudioBarrier) :
    transmissionGain (w::walls) a b =
      (if (w.bounds.clipSegment a b).isSome then w.transmission else 1) *
        transmissionGain walls a b := by
  simp only [transmissionGain,crossings,List.filterMap_cons]
  cases w.bounds.clipSegment a b <;> simp [Rat.one_mul]

theorem transmission_append (more : List AudioBarrier) :
    transmissionGain (walls ++ more) a b =
      transmissionGain walls a b * transmissionGain more a b := by
  induction walls with
  | nil => simp [transmissionGain,crossings,Rat.one_mul]
  | cons w ws ih =>
    rw [List.cons_append,transmission_cons,ih,transmission_cons,Rat.mul_assoc]

theorem transmission_append_le (more : List AudioBarrier) :
    transmissionGain (walls ++ more) a b ≤ transmissionGain walls a b := by
  rw [transmission_append]
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left
    (transmission_bounds more a b).2 (transmission_bounds walls a b).1

theorem transmission_reverse :
    transmissionGain walls a b = transmissionGain walls b a := by
  have rev (p q : Vector3) (t : Rat) : p.lerp q t = q.lerp p (1-t) := by
    simp only [Vector3.lerp,Vector3.mk.injEq]
    grind
  have flip (w : AudioBarrier) (p q : Vector3) (hit : (w.bounds.clipSegment p q).isSome) :
      (w.bounds.clipSegment q p).isSome := by
    obtain ⟨t,lo,hi,inside⟩ := (w.bounds.clipSegment_isSome p q).mp hit
    rw [rev] at inside
    exact (w.bounds.clipSegment_isSome q p).mpr ⟨1-t,by grind,by grind,inside⟩
  induction walls with
  | nil => simp [transmissionGain,crossings]
  | cons w ws ih =>
    rw [transmission_cons,transmission_cons,ih]
    have eq : (w.bounds.clipSegment a b).isSome ↔ (w.bounds.clipSegment b a).isSome :=
      ⟨flip w a b,flip w b a⟩
    simp only [eq]

end AudioBarrier

/-- Linear amplitude multipliers for the two output channels. -/
structure StereoGain where
  left : Rat
  right : Rat
  deriving DecidableEq, Repr

def StereoGain.total (g : StereoGain) := g.left + g.right

/-- Constant-sum panning along the listener's local X axis. At a lateral
distance of `width` or more, one channel carries the entire signal. -/
structure StereoPan where
  width : Rat
  positive : 0 < width := by decide +kernel
  deriving DecidableEq, Repr

namespace StereoPan
variable (pan : StereoPan)

/-- Fraction routed to the right channel at a signed lateral offset. -/
def rightShare (x : Rat) : Rat :=
  max 0 (min 1 ((pan.width+x)/(pan.width+pan.width)))

theorem share_bounds (x : Rat) : 0 ≤ pan.rightShare x ∧ pan.rightShare x ≤ 1 := by
  simp only [rightShare,Rat.max_def,Rat.min_def]
  grind

theorem right_iff (x : Rat) : pan.rightShare x = 1 ↔ pan.width ≤ x := by
  have pos : 0 < pan.width+pan.width := by have := pan.positive; grind
  have eq := Rat.div_lt_iff (a := pan.width+x) (c := 1) pos
  rw [Rat.one_mul] at eq
  simp only [rightShare,Rat.max_def,Rat.min_def]
  grind

theorem mirror (x : Rat) : pan.rightShare (-x) = 1 - pan.rightShare x := by
  let w := pan.width+pan.width
  have pos : 0 < w := by unfold w; have := pan.positive; grind
  have eq : (pan.width + -x)/w + (pan.width+x)/w = 1 := by
    rw [Rat.div_def,Rat.div_def,← Rat.add_mul,show pan.width + -x + (pan.width+x) = w by
      unfold w; grind,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)]
  unfold w at eq
  simp only [rightShare,Rat.max_def,Rat.min_def]
  grind

theorem left_iff (x : Rat) : pan.rightShare x = 0 ↔ x ≤ -pan.width := by
  have := pan.right_iff (-x)
  rw [mirror] at this
  grind

theorem monotone {x y : Rat} (le : x ≤ y) : pan.rightShare x ≤ pan.rightShare y := by
  have pos : 0 < pan.width+pan.width := by have := pan.positive; grind
  have := Rat.mul_le_mul_of_nonneg_right
    (show pan.width+x ≤ pan.width+y by grind) (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  simp only [rightShare,Rat.max_def,Rat.min_def,Rat.div_def]
  grind

/-- Split a mono gain after distance attenuation and barrier transmission. -/
def splitGain (x gain : Rat) : StereoGain :=
  let r := pan.rightShare x
  ⟨gain*(1-r),gain*r⟩

theorem split_total (x gain : Rat) : (pan.splitGain x gain).total = gain := by
  simp only [splitGain,StereoGain.total]
  grind

theorem split_nonneg (x gain : Rat) (lo : 0 ≤ gain) :
    0 ≤ (pan.splitGain x gain).left ∧ 0 ≤ (pan.splitGain x gain).right := by
  obtain ⟨l,h⟩ := pan.share_bounds x
  exact ⟨Rat.mul_nonneg lo (by grind),Rat.mul_nonneg lo l⟩

theorem split_mirror (x gain : Rat) :
    pan.splitGain (-x) gain = ⟨(pan.splitGain x gain).right,(pan.splitGain x gain).left⟩ := by
  simp only [splitGain,mirror,StereoGain.mk.injEq]
  grind

/-- The source is in world coordinates. The listening point is local to
the listener pose. Positive local X points right. -/
def atPoint (source : Vector3) (listener : Rigid3) (ear : Vector3) (gain : Rat) :=
  pan.splitGain ((listener.inverse.point source).x-ear.x) gain

theorem atPoint_rigid (move listener : Rigid3) (source ear : Vector3) (gain : Rat) :
    pan.atPoint (move.point source) (move.compose listener) ear gain =
      pan.atPoint source listener ear gain := by
  have eq : (move.compose listener).inverse.point (move.point source) =
      listener.inverse.point source := by
    have h := (move.compose listener).inverse_point (listener.inverse.point source)
    rw [Rigid3.compose_point,Rigid3.point_inverse] at h
    exact h
  rw [atPoint,eq,atPoint]

end StereoPan

/-- Absolute arrival ticks at the left and right ears. -/
structure EarArrival where
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

/-- Direct propagation at constant speed. The emission point stays fixed.
The ears lie on either side of the listening point along local X. -/
structure SoundTravel where
  speed : Rat
  halfSpan : Rat := 0
  positive : 0 < speed := by decide +kernel
  nonneg : 0 ≤ halfSpan := by decide +kernel
  deriving DecidableEq, Repr

namespace SoundTravel
variable (sound : SoundTravel)

private def reachSq (n : Nat) : Rat :=
  let d := (n : Rat) * sound.speed
  d*d

private theorem reach_mono {i j : Nat} (le : i ≤ j) :
    sound.reachSq i ≤ sound.reachSq j := by
  have pos := Rat.le_of_lt sound.positive
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) pos
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg Rat.natCast_nonneg pos))
    (Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg Rat.natCast_nonneg pos))

-- The larger of one and the squared distance bounds the distance itself.
private def upper (d : Rat) := (max 1 d / sound.speed).ceil.toNat

private theorem upper_reaches (d : Rat) : d ≤ sound.reachSq (sound.upper d) := by
  have bound (n : Nat) : sound.upper d ≤ n ↔ max 1 d ≤ (n : Rat)*sound.speed := by
    rw [upper,Int.toNat_le,Rat.ceil_le_iff,Rat.intCast_natCast,← Rat.not_lt,
      Rat.lt_div_iff sound.positive,Rat.not_lt]
  have h := (bound _).mp (Nat.le_refl (sound.upper d))
  let x := (sound.upper d : Rat)*sound.speed
  have one : 1 ≤ x := by unfold x; simp only [Rat.max_def] at h; grind
  have le : d ≤ x := by unfold x; simp only [Rat.max_def] at h; grind
  have mul := Rat.mul_le_mul_of_nonneg_right one (show 0 ≤ x by grind)
  rw [Rat.one_mul] at mul
  exact Rat.le_trans le mul

/-- First elapsed tick whose travel distance covers the offset.
A coincident source has zero delay. -/
def delay (offset : Vector3) : Nat :=
  Threshold.least (fun n => offset.normSq ≤ sound.reachSq n) (sound.upper offset.normSq)

theorem delay_le_iff (offset : Vector3) (n : Nat) :
    sound.delay offset ≤ n ↔
      offset.normSq ≤ ((n : Rat)*sound.speed)*((n : Rat)*sound.speed) := by
  have spec := Threshold.least_spec (fun k => decide (offset.normSq ≤ sound.reachSq k))
    (fun k => offset.normSq ≤ sound.reachSq k) (by simp)
    (fun ok le => Rat.le_trans ok (sound.reach_mono le)) _ (sound.upper_reaches offset.normSq)
  exact ⟨fun le => Rat.le_trans spec.1 (sound.reach_mono le),spec.2 n⟩

theorem delay_mono {a b : Vector3} (le : a.normSq ≤ b.normSq) :
    sound.delay a ≤ sound.delay b :=
  (sound.delay_le_iff a _).mpr
    (Rat.le_trans le ((sound.delay_le_iff b _).mp (Nat.le_refl _)))

/-- First arrival at each ear for a source offset expressed in listener
coordinates. Positive X points right. -/
def arrivals (offset : Vector3) (emitted : Nat) : EarArrival :=
  ⟨emitted + sound.delay ⟨offset.x+sound.halfSpan,offset.y,offset.z⟩,
   emitted + sound.delay ⟨offset.x-sound.halfSpan,offset.y,offset.z⟩⟩

/-- The nearer ear receives the signal no later than the farther one.
Rounding to whole ticks can give equal arrival times. -/
theorem right_first (offset : Vector3) (emitted : Nat) (side : 0 ≤ offset.x) :
    (sound.arrivals offset emitted).right ≤ (sound.arrivals offset emitted).left := by
  apply Nat.add_le_add_left
  apply sound.delay_mono
  have := Rat.mul_nonneg side sound.nonneg
  simp only [Vector3.normSq]
  grind

theorem left_first (offset : Vector3) (emitted : Nat) (side : offset.x ≤ 0) :
    (sound.arrivals offset emitted).left ≤ (sound.arrivals offset emitted).right := by
  apply Nat.add_le_add_left
  apply sound.delay_mono
  have := Rat.mul_nonneg (show 0 ≤ -offset.x by grind) sound.nonneg
  simp only [Vector3.normSq]
  grind

/-- Whether a listener has been reached at elapsed time `t`. The offset
points from the initial listener position to the emission point. -/
def InRange (offset velocity : Vector3) (t : Rat) : Prop :=
  let d := offset - ⟨velocity.x*t,velocity.y*t,velocity.z*t⟩
  d.normSq ≤ (sound.speed*t)*(sound.speed*t)

private def gap (offset velocity : Vector3) : Quadratic :=
  ⟨velocity.normSq - sound.speed*sound.speed,
   -2*(offset.x*velocity.x + offset.y*velocity.y + offset.z*velocity.z),offset.normSq⟩

private theorem gap_iff (offset velocity : Vector3) (t : Rat) :
    (sound.gap offset velocity).value t ≤ 0 ↔ sound.InRange offset velocity t := by
  simp only [gap,Quadratic.value,InRange,Vector3.normSq,Vector3.sub_eq]
  grind

/-- First elapsed tick by which a straight-moving listener encounters the
wave, and a rational elapsed time in range. The witness may follow entry.
A fast listener can pass through the wave between consecutive ticks. -/
def movingDelay (offset velocity : Vector3) (cap : Nat) :=
  (sound.gap offset velocity).firstNonpositive cap

theorem movingDelay_spec (offset velocity : Vector3) (cap : Nat) :
    let hit := fun (n : Nat) (t : Rat) => 0 ≤ t ∧ t ≤ n ∧ sound.InRange offset velocity t
    match sound.movingDelay offset velocity cap with
    | none => ¬ ∃ t, hit cap t
    | some (n,t) => hit n t ∧ n ≤ cap ∧ ∀ k, (∃ s, hit k s) → n ≤ k := by
  have spec := (sound.gap offset velocity).firstNonpositive_spec cap
  simp only [gap_iff] at spec
  unfold movingDelay
  cases e : (sound.gap offset velocity).firstNonpositive cap with
  | none => rw [e] at spec; exact spec cap (Nat.le_refl _)
  | some pair => cases pair; rw [e] at spec; exact spec

/-- A stationary listener gives the same delay as the unbounded search
whenever the deadline permits that delay. -/
theorem movingDelay_stationary (offset : Vector3) (cap : Nat) :
    (sound.movingDelay offset ⟨0,0,0⟩ cap).map Prod.fst =
      if sound.delay offset ≤ cap then some (sound.delay offset) else none := by
  have eq (n : Nat) : (∃ t : Rat, 0 ≤ t ∧ t ≤ n ∧ sound.InRange offset ⟨0,0,0⟩ t) ↔
      sound.delay offset ≤ n := by
    rw [delay_le_iff]
    have same (t : Rat) : sound.InRange offset ⟨0,0,0⟩ t ↔
        offset.normSq ≤ (t*sound.speed)*(t*sound.speed) := by
      simp only [InRange,Vector3.sub_eq,Vector3.normSq]
      grind
    constructor
    · rintro ⟨t,lo,hi,hit⟩
      have pos := Rat.le_of_lt sound.positive
      have le := Rat.mul_le_mul_of_nonneg_right hi pos
      apply Rat.le_trans ((same t).mp hit)
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right le (Rat.mul_nonneg lo pos))
        (Rat.mul_le_mul_of_nonneg_left le (Rat.mul_nonneg Rat.natCast_nonneg pos))
    · exact fun h => ⟨n,Rat.natCast_nonneg,Rat.le_refl,(same _).mpr h⟩
  have spec := sound.movingDelay_spec offset ⟨0,0,0⟩ cap
  cases h : sound.movingDelay offset ⟨0,0,0⟩ cap with
  | none =>
    rw [h] at spec
    rw [ite_eq_right (fun le => spec ((eq cap).mpr le))]
    rfl
  | some pair =>
    obtain ⟨n,t⟩ := pair
    rw [h] at spec
    obtain ⟨hit,le,best⟩ := spec
    have lower := (eq n).mp ⟨t,hit⟩
    have upper := best (sound.delay offset) ((eq _).mpr (Nat.le_refl _))
    simp [Nat.le_trans lower le,Nat.le_antisymm upper lower]

/-- Absolute arrival ticks for ears moving at a shared velocity with fixed
orientation. Each ear can independently miss the elapsed deadline. -/
def movingArrivals (offset velocity : Vector3) (emitted cap : Nat) : Option Nat × Option Nat :=
  let arrival := fun (x : Rat) =>
    (sound.movingDelay ⟨x,offset.y,offset.z⟩ velocity cap).map fun result => emitted + result.1
  (arrival (offset.x+sound.halfSpan),arrival (offset.x-sound.halfSpan))

end SoundTravel

/-- Source and listener paths start at a shared root. Points are local to
the corresponding mounted model. -/
structure SpatialAudio (S : Type) where
  curve : DistanceGain
  source : List S
  listener : List S
  sourcePoint : Vector3 := ⟨0,0,0⟩
  listenerPoint : Vector3 := ⟨0,0,0⟩
  deriving DecidableEq, Repr

namespace SpatialAudio
variable {I S D : Type} [DecidableEq I] [DecidableEq S]
  (path : SpatialAudio S) (parts : Assembly I S D) (root : I)

private def mounts : MountContact S :=
  ⟨path.source,path.sourcePoint,path.listener,path.listenerPoint,path.curve.outer⟩

/-- Distance multiplier at one pose. Left errors refer to the source,
right errors to the listener. -/
def sample (frames : I → S → I → Option Joint3) : Except (ContactIssue I S) Rat :=
  match parts.mountOffset root path.mounts frames with
  | .error err => .error err
  | .ok d => .ok (path.curve.atSq d.normSq)

private def atMounts {O : Type} (frames : I → S → I → Option Joint3) (world : Rigid3)
    (route : Vector3 → Rigid3 → O) : Except (ContactIssue I S) O :=
  match parts.placeAt frames root world path.source, parts.placeAt frames root world path.listener with
  | .error err, _ => .error (.left err)
  | _, .error err => .error (.right err)
  | .ok (_,p), .ok (_,q) => .ok (route (p.point path.sourcePoint) q)

private def render {O : Type} (frames : I → S → I → Option Joint3) (world : Rigid3)
    (walls : List AudioBarrier) (route : Vector3 → Rigid3 → Rat → O) : Except (ContactIssue I S) O :=
  path.atMounts parts root frames world fun a q =>
    let b := q.point path.listenerPoint
    route a q (path.curve.between a b * AudioBarrier.transmissionGain walls a b)

/-- Direct arrival ticks from a single pose at emission. Compute timing
independently of gain, so silent paths still have geometric arrival times. -/
def arrivals (frames : I → S → I → Option Joint3) (world : Rigid3)
    (sound : SoundTravel) (emitted : Nat) : Except (ContactIssue I S) EarArrival :=
  path.atMounts parts root frames world fun a q =>
    sound.arrivals (q.inverse.point a - path.listenerPoint) emitted

/-- Resolve the emission pose, then translate the listener at a constant
world-space velocity. Return absolute ticks in left, right order.
The cap measures elapsed ticks from emission. -/
def movingArrivals (frames : I → S → I → Option Joint3) (world : Rigid3)
    (sound : SoundTravel) (velocity : Vector3) (emitted cap : Nat) :
    Except (ContactIssue I S) (Option Nat × Option Nat) :=
  path.atMounts parts root frames world fun a q =>
    sound.movingArrivals (q.inverse.point a - path.listenerPoint)
      (q.rotation.inverse.rotate velocity) emitted cap

/-- Moving the entire assembly preserves both arrival times. -/
theorem arrivals_rebase {frames : I → S → I → Option Joint3} {world : Rigid3}
    {sound : SoundTravel} {emitted : Nat} {times : EarArrival}
    (ok : path.arrivals parts root frames world sound emitted = .ok times) (target : Rigid3) :
    path.arrivals parts root frames target sound emitted = .ok times := by
  unfold arrivals atMounts at ok ⊢
  split at ok <;> try contradiction
  rename_i x p y q left right
  cases ok
  obtain ⟨p',l,hp⟩ := parts.placeAt_rebase root left target
  obtain ⟨q',r,hq⟩ := parts.placeAt_rebase root right target
  have eq : q'.inverse.point (p'.point path.sourcePoint) =
      q.inverse.point (p.point path.sourcePoint) := by
    have h := q'.inverse_point (q.inverse.point (p.point path.sourcePoint))
    rw [hq,Rigid3.point_inverse,← hp] at h
    exact h
  simp only [l,r,eq]

/-- Combined distance and barrier multiplier. Resolve both paths in the
same world pose before clipping the direct segment against the walls. -/
def through (frames : I → S → I → Option Joint3) (world : Rigid3)
    (walls : List AudioBarrier) : Except (ContactIssue I S) Rat :=
  path.render parts root frames world walls (fun _ _ gain => gain)

/-- Pan the attenuated signal using the resolved listener orientation.
The channel sum equals `through`, including when a wall blocks the path. -/
def stereo (frames : I → S → I → Option Joint3) (world : Rigid3)
    (walls : List AudioBarrier) (pan : StereoPan) : Except (ContactIssue I S) StereoGain :=
  path.render parts root frames world walls (fun a q => pan.atPoint a q path.listenerPoint)

/-- Summing the channels recovers the mono gain. Placement errors are unchanged. -/
theorem stereo_total (frames : I → S → I → Option Joint3) (world : Rigid3)
    (walls : List AudioBarrier) (pan : StereoPan) :
    (match path.stereo parts root frames world walls pan with
     | .error e => Except.error e
     | .ok g => .ok g.total) = path.through parts root frames world walls := by
  unfold stereo through render atMounts
  cases parts.placeAt frames root world path.source <;>
    cases parts.placeAt frames root world path.listener <;>
    simp [StereoPan.atPoint,StereoPan.split_total]

theorem stereo_nonneg {frames : I → S → I → Option Joint3} {world : Rigid3}
    {walls : List AudioBarrier} {pan : StereoPan} {gain : StereoGain}
    (ok : path.stereo parts root frames world walls pan = .ok gain) :
    0 ≤ gain.left ∧ 0 ≤ gain.right := by
  unfold stereo render atMounts at ok
  split at ok <;> try contradiction
  rename_i x p y q _ _
  cases ok
  apply StereoPan.split_nonneg
  exact Rat.mul_nonneg (path.curve.bounds _).1 (AudioBarrier.transmission_bounds walls _ _).1

/-- Barriers cannot amplify the distance-only signal. -/
theorem through_bounds {frames : I → S → I → Option Joint3} {world : Rigid3}
    {walls : List AudioBarrier} {gain : Rat}
    (ok : path.through parts root frames world walls = .ok gain) :
    0 ≤ gain ∧ ∃ dry, path.sample parts root frames = .ok dry ∧ gain ≤ dry := by
  unfold through render atMounts at ok
  split at ok <;> try contradiction
  rename_i x p y q left right
  cases ok
  obtain ⟨p',l,hp⟩ := parts.placeAt_rebase root left {}
  obtain ⟨q',r,hq⟩ := parts.placeAt_rebase root right {}
  have dry := (path.curve.bounds (p.point path.sourcePoint - q.point path.listenerPoint).normSq).1
  obtain ⟨lo,hi⟩ := AudioBarrier.transmission_bounds walls
    (p.point path.sourcePoint) (q.point path.listenerPoint)
  refine ⟨Rat.mul_nonneg dry lo,path.curve.between (p.point path.sourcePoint)
    (q.point path.listenerPoint),?_,?_⟩
  · simp only [sample,Assembly.mountOffset,mounts,l,r,hp,hq,Rigid3.distance]
    rfl
  · simpa only [DistanceGain.between,Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hi dry

variable (slides : I → S → I → Option JointSlide)

/-- A fraction of the slide attaining maximum distance gain, paired with
that gain. Ties use the closest approach, which can follow the first peak. -/
def peak : Except (ContactIssue I S) (Rat × Rat) :=
  match parts.closestSlide root path.mounts slides with
  | .error err => .error err
  | .ok m => .ok (m.fraction,path.curve.atSq m.gapSq)

/-- The reported gain occurs at the returned fraction and bounds every
sample throughout the linear slide. -/
theorem peak_spec {u gain : Rat} (ok : path.peak parts root slides = .ok (u,gain)) :
    0 ≤ u ∧ u ≤ 1 ∧ path.sample parts root (Assembly.slideFrames slides u) = .ok gain ∧
    ∀ t : Rat, 0 ≤ t → t ≤ 1 → ∃ v,
      path.sample parts root (Assembly.slideFrames slides t) = .ok v ∧ v ≤ gain := by
  unfold peak at ok
  split at ok <;> try contradiction
  rename_i m found
  cases ok
  obtain ⟨lo,hi,best⟩ := parts.closestSlide_spec root path.mounts slides found
  refine ⟨lo,hi,?_,?_⟩
  · obtain ⟨d,hit,_,eq⟩ := best _ lo hi
    simp [sample,hit,eq rfl]
  · intro t l h
    obtain ⟨d,hit,le,_⟩ := best t l h
    exact ⟨_,by simp [sample,hit],path.curve.antitone le⟩

/-- A trigger level is reached somewhere on the slide exactly when the
peak meets it. This includes the start and the end. -/
theorem reaches_iff {u gain : Rat} (ok : path.peak parts root slides = .ok (u,gain))
    (level : Rat) :
    (∃ t v, 0 ≤ t ∧ t ≤ 1 ∧
      path.sample parts root (Assembly.slideFrames slides t) = .ok v ∧ level ≤ v) ↔
      level ≤ gain := by
  obtain ⟨lo,hi,hit,best⟩ := path.peak_spec parts root slides ok
  constructor
  · rintro ⟨t,v,l,h,atTime,le⟩
    obtain ⟨w,found,bound⟩ := best t l h
    rw [atTime] at found
    cases found
    exact Rat.le_trans le bound
  · exact fun le => ⟨u,gain,lo,hi,hit,le⟩

private def passes (g : DistanceGain) (level : Rat) (strict : Bool) (d : Rat) : Bool :=
  if strict then level < g.atSq d else level ≤ g.atSq d

private theorem passes_closed (g : DistanceGain) (level : Rat) (strict : Bool)
    {x y : Rat} (le : x ≤ y) (hit : passes g level strict y) :
    passes g level strict x := by
  have := g.antitone le
  cases strict <;> simp [passes] at hit ⊢ <;> grind

/-- Half-open window on the playback clock where the distance multiplier
meets the level. The slide starts at `start` and includes `start + ticks`.
Use strict comparison at zero to exclude silent samples. -/
def gainWindow (start ticks : Nat) (level : Rat) (strict : Bool := false) :
    Except (ContactIssue I S) (Option Window) :=
  match parts.slideDistanceTicks root path.mounts slides ticks
      (passes path.curve level strict) (passes_closed path.curve level strict) with
  | .error err => .error err
  | .ok none => .ok none
  | .ok (some (lo,hi)) =>
    if h : lo ≤ hi then .ok (some ⟨start+lo,start+hi+1,by omega⟩) else .ok none

/-- Membership is equivalent to sampling the slide at the corresponding
local tick and comparing the multiplier. This includes zero-duration slides. -/
theorem gainWindow_iff (start ticks : Nat) (level : Rat) (strict : Bool)
    {out : Option Window} (ok : path.gainWindow parts root slides start ticks level strict = .ok out)
    (tick : Nat) :
    out.any (fun w => w.active tick) ↔
      start ≤ tick ∧ tick ≤ start+ticks ∧ ∃ gain,
        path.sample parts root (Assembly.slideFrames slides
          (Assembly.slideFraction ticks (tick-start))) = .ok gain ∧
        (if strict then level < gain else level ≤ gain) := by
  let hit := fun n => ∃ d,
    parts.mountOffset root path.mounts
      (Assembly.slideFrames slides (Assembly.slideFraction ticks n)) = .ok d ∧
    passes path.curve level strict d.normSq
  have eq (n : Nat) :
      (∃ gain, path.sample parts root (Assembly.slideFrames slides
        (Assembly.slideFraction ticks n)) = .ok gain ∧
        (if strict then level < gain else level ≤ gain)) ↔ hit n := by
    unfold sample hit
    cases parts.mountOffset root path.mounts
      (Assembly.slideFrames slides (Assembly.slideFraction ticks n)) <;>
      cases strict <;> simp [passes]
  rw [eq]
  have spec {result : Option (Nat × Nat)} := parts.slideDistanceTicks_spec root path.mounts slides ticks
    (passes path.curve level strict) (passes_closed path.curve level strict) (result := result)
  unfold gainWindow at ok
  split at ok
  · contradiction
  · rename_i found
    have no : ∀ n, n ≤ ticks → ¬hit n := spec found
    cases ok
    simp only [Option.any_none,Bool.false_eq_true,false_iff]
    exact fun ⟨_,le,h⟩ => no _ (by omega) h
  · rename_i lo hi found
    have bounds : lo ≤ hi ∧ ∀ n, lo ≤ n ∧ n ≤ hi ↔ n ≤ ticks ∧ hit n := spec found
    rw [dite_eq_left bounds.1] at ok
    cases ok
    simp only [Option.any_some,Window.active,Bool.and_eq_true,decide_eq_true_eq]
    rw [show tick ≤ start+ticks ↔ tick-start ≤ ticks by omega,← bounds.2]
    omega

end SpatialAudio
end Gamelib
