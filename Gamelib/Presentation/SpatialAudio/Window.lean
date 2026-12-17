import Gamelib.Presentation.SpatialAudio.Source
import Gamelib.Presentation.Placement.Ticks
import Gamelib.Time.Schedule.Window

/-! Locate playback ticks that meet a gain threshold. -/

namespace Gamelib

namespace SpatialAudio
variable {I S D : Type} [DecidableEq I] [DecidableEq S]
  (path : SpatialAudio S) (parts : Assembly I S D) (root : I)

variable (slides : I → S → I → Option JointSlide)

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
    constructor
    · rintro ⟨gain,ok,yes⟩
      obtain ⟨d,found,rfl⟩ := (path.sample_iff parts root _ gain).mp ok
      exact ⟨d,found,by cases strict <;> simpa [passes] using yes⟩
    · rintro ⟨d,found,yes⟩
      exact ⟨_,(path.sample_iff parts root _ _).mpr ⟨d,found,rfl⟩,
        by cases strict <;> simpa [passes] using yes⟩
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
