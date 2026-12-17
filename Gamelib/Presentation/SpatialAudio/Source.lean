import Gamelib.Presentation.Placement.Contact
import Gamelib.Presentation.SpatialAudio.Gain

/-! Sample distance gain between two points on a mounted assembly. -/

namespace Gamelib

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

/-- Source and listener paths as a contact pair. The contact limit includes the
outer radius where distance gain is already zero. -/
def mounts : MountContact S :=
  ⟨path.source,path.sourcePoint,path.listener,path.listenerPoint,path.curve.outer⟩

/-- Distance multiplier at one pose. Left errors refer to the source,
right errors to the listener. -/
def sample (frames : I → S → I → Option Joint3) : Except (ContactIssue I S) Rat :=
  match parts.mountOffset root path.mounts frames with
  | .error err => .error err
  | .ok d => .ok (path.curve.atSq d.normSq)

/-- A successful sample uses the squared offset in root space. -/
theorem sample_iff (frames : I → S → I → Option Joint3) (gain : Rat) :
    path.sample parts root frames = .ok gain ↔
      ∃ d, parts.mountOffset root path.mounts frames = .ok d ∧ path.curve.atSq d.normSq = gain := by
  unfold sample
  cases parts.mountOffset root path.mounts frames <;> simp

theorem sample_bounds {frames : I → S → I → Option Joint3} {gain : Rat}
    (ok : path.sample parts root frames = .ok gain) : 0 ≤ gain ∧ gain ≤ 1 := by
  obtain ⟨d,_,rfl⟩ := (path.sample_iff parts root frames gain).mp ok
  exact path.curve.bounds d.normSq

/-- Positive distance gain requires both mounts and a separation strictly inside
the outer radius. This test precedes barriers and channel mixing. -/
theorem sample_positive_iff (frames : I → S → I → Option Joint3) :
    (∃ gain, path.sample parts root frames = .ok gain ∧ 0 < gain) ↔
      ∃ d, parts.mountOffset root path.mounts frames = .ok d ∧
        d.normSq < path.curve.outer * path.curve.outer := by
  constructor
  · rintro ⟨gain,ok,pos⟩
    obtain ⟨d,hit,rfl⟩ := (path.sample_iff parts root frames gain).mp ok
    exact ⟨d,hit,(path.curve.positive_iff _).mp pos⟩
  · rintro ⟨d,hit,lt⟩
    exact ⟨_,(path.sample_iff parts root frames _).mpr ⟨d,hit,rfl⟩,
      (path.curve.positive_iff _).mpr lt⟩

end SpatialAudio
end Gamelib
