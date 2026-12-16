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
  nonneg : 0 ≤ inner := by decide
  ordered : inner < outer := by decide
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
