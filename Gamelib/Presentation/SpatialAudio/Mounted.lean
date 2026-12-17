import Gamelib.Presentation.SpatialAudio.Source
import Gamelib.Presentation.SpatialAudio.Barrier
import Gamelib.Presentation.SpatialAudio.Pan
import Gamelib.Presentation.SpatialAudio.Travel

/-! Apply barriers, panning and sound travel to mounted sources and listeners. -/

namespace Gamelib

namespace SpatialAudio
variable {I S D : Type} [DecidableEq I] [DecidableEq S]
  (path : SpatialAudio S) (parts : Assembly I S D) (root : I)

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

end SpatialAudio
end Gamelib
