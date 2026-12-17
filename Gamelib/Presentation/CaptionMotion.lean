import Gamelib.Space.PixelPath
import Gamelib.Space.PixelSlide
import Gamelib.Presentation.CaptionMotion.Basic
import Gamelib.Time.Settings.Sampling

namespace Gamelib.Caption.Motion

/-- Move the mask or an effect by rebuilding its geometry only at pixel changes. -/
def slide (path : PixelSlide) (render : Point2 → GlyphMask) (minimumRun : Nat := 0) : Motion :=
  ⟨render path.origin,path.changes render,minimumRun⟩

theorem slide_frame (path : PixelSlide) (render : Point2 → GlyphMask) (minimumRun t : Nat) :
    (slide path render minimumRun).frame t = render (path.position t) :=
  path.replay render t

/-- Follow a sequence of pixel keys, preserving the caption clock across turns and holds. -/
def follow (path : PixelPath) (render : Point2 → GlyphMask) (minimumRun : Nat := 0) : Motion :=
  ⟨render path.first.event,path.changes render,minimumRun⟩

theorem follow_frame (path : PixelPath) (render : Point2 → GlyphMask) (minimumRun t : Nat) :
    (follow path render minimumRun).frame t = render (path.position t) :=
  path.replay render t

/-- Rebuild one mask after both paths have advanced for the current tick. -/
def followPair (a b : PixelPath) (render : Point2 → Point2 → GlyphMask)
    (minimumRun : Nat := 0) : Motion :=
  ⟨render a.first.event b.first.event,
    Timed.combine a.first.event (a.changes id) b.first.event (b.changes id) render,minimumRun⟩

theorem followPair_frame (a b : PixelPath) (render : Point2 → Point2 → GlyphMask)
    (minimumRun t : Nat) :
    (followPair a b render minimumRun).frame t = render (a.position t) (b.position t) := by
  simp only [frame,followPair,Timed.combine_replay]
  have left := a.replay id t
  have right := b.replay id t
  simp only [id_eq] at left right
  rw [left,right]

/-- Apply moving effects above the mask's fixed background effects and
below its ink. Later tracks draw over earlier ones. -/
def movingEffects (mask : GlyphMask)
    (tracks : List (PixelPath × (Point2 → Rect × LightLayer))) : Motion :=
  let scene := PixelPath.synchronize tracks fun effects =>
    {mask with field := {mask.field with effects := mask.field.effects ++ effects}}
  ⟨scene.1,scene.2,mask.field.style.minimumRun⟩

theorem movingEffects_frame (mask : GlyphMask)
    (tracks : List (PixelPath × (Point2 → Rect × LightLayer))) (t : Nat) :
    (movingEffects mask tracks).frame t =
      {mask with field := {mask.field with effects := mask.field.effects ++
        (tracks.map fun (path,build) => build (path.position t))}} := by
  unfold frame movingEffects
  exact PixelPath.synchronize_replay tracks (fun effects =>
    {mask with field := {mask.field with effects := mask.field.effects ++ effects}}) t

end Gamelib.Caption.Motion
