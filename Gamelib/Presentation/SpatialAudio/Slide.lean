import Gamelib.Presentation.SpatialAudio.Source
import Gamelib.Presentation.Placement.Slide

/-! Find peak distance gain over a continuous joint slide. -/

namespace Gamelib

namespace SpatialAudio
variable {I S D : Type} [DecidableEq I] [DecidableEq S]
  (path : SpatialAudio S) (parts : Assembly I S D) (root : I)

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

end SpatialAudio
end Gamelib
