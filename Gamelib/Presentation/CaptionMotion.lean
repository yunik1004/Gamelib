import Gamelib.Space.PixelPath
import Gamelib.Space.PixelSlide
import Gamelib.Presentation.CaptionLayers
import Gamelib.Time.Settings
import Gamelib.Time.Coverage

namespace Gamelib.Caption

/-- Each update replaces the entire mask and scene at its tick. Reading
requirements apply to the track across all frames. -/
structure Motion where
  initial : GlyphMask
  changes : Timeline Nat GlyphMask
  minimumRun : Nat := 0

namespace Motion
variable {C : Type} (m : Motion) (row : Caption C)

def frame (t : Nat) := Timed.valueAt m.initial m.changes t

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

/-- Keep the original caption slot for every fade, even after a change. -/
def runs := Timed.selectRuns m.initial m.changes (fun mask => mask.runs row) row.slot

theorem runs_spec :
    (m.runs row).Pairwise (fun a b => a.stop < b.start) ∧
      ∀ t, (∃ v ∈ m.runs row, v.active t) ↔
        row.slot.active t ∧ (m.frame t).failures row t = some [] := by
  obtain ⟨sep,mem⟩ := Timed.selectRuns_spec m.initial m.changes (fun mask => mask.runs row) row.slot
  refine ⟨sep,fun t => ?_⟩
  rw [runs,mem,frame,GlyphMask.failures_empty_iff]
  rw [((Timed.valueAt m.initial m.changes t).runs_spec row).2]
  simp

/-- Ignore frames superseded before the slot or at the same tick. -/
def firstInvalid := Timed.firstFailure? m.initial m.changes
  (fun mask part => if mask.valid then none else some part.start) row.slot

theorem firstInvalid_spec :
    match m.firstInvalid row with
    | none => ∀ t, row.slot.active t → (m.frame t).Valid
    | some t => row.slot.active t ∧ ¬(m.frame t).Valid ∧
        ∀ u, row.slot.active u → u < t → (m.frame u).Valid := by
  unfold firstInvalid frame
  refine Timed.firstFailure_spec m.initial m.changes
    (fun mask part => if mask.valid then none else some part.start) (fun mask _ => mask.Valid) ?_ row.slot
  intro mask s
  by_cases h : mask.valid
  · simp [h,mask.valid_iff.mp h]
  · simp [h,← GlyphMask.valid_iff,Window.active,s.ordered]
    omega

def accepts (need : Nat) :=
  (m.firstInvalid row).isNone &&
    (let ws := m.runs row
     need ≤ Window.totalTicks ws && Window.continuous ws m.minimumRun)

theorem accepts_iff (need : Nat) :
    m.accepts row need ↔
      (∀ t, row.slot.active t → (m.frame t).Valid) ∧
      need ≤ ((List.range' row.slot.start (row.slot.stop-row.slot.start)).filter fun t =>
        (m.frame t).failures row t == some []).length ∧
      ∃ start, ∀ t, start ≤ t → t < start+m.minimumRun →
        row.slot.active t ∧ (m.frame t).failures row t = some [] := by
  have valid := m.firstInvalid_spec row
  obtain ⟨sep,mem⟩ := m.runs_spec row
  have eq (t) : (∃ v ∈ m.runs row, v.active t) ↔ row.slot.active t ∧
      ((m.frame t).failures row t == some []) := by simp [mem]
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,Window.totalTicks_eq _ sep _ _ eq,
    Window.continuous_iff _ sep,mem]
  cases h : m.firstInvalid row <;> rw [h] at valid <;> simp <;> grind

/-- Locate the first unreadable tick, including an invalid active frame. -/
def firstMiss : Option Nat :=
  let t := Window.coveredUntil (m.runs row) row.slot.start
  if t < row.slot.stop then some t else none

theorem firstMiss_spec :
    match m.firstMiss row with
    | none => ∀ t, row.slot.active t → (m.frame t).failures row t = some []
    | some t => row.slot.active t ∧ (m.frame t).failures row t ≠ some [] ∧
        ∀ u, row.slot.active u → u < t → (m.frame u).failures row u = some [] := by
  obtain ⟨lo,cover,miss⟩ := Window.coveredUntil_spec (m.runs row) row.slot.start
  have mem := (m.runs_spec row).2
  simp only [firstMiss]
  by_cases before : Window.coveredUntil (m.runs row) row.slot.start < row.slot.stop
  · rw [ite_eq_left before]
    have on : row.slot.active (Window.coveredUntil (m.runs row) row.slot.start) := by
      simp [Window.active]; omega
    refine ⟨on,?_,fun u h lt => (mem u |>.mp (cover u (by simp [Window.active] at h; omega) lt)).2⟩
    intro ok
    obtain ⟨w,hw,hit⟩ := (mem _).mpr ⟨on,ok⟩
    exact miss w hw hit
  · rw [ite_eq_right before]
    intro t on
    simp [Window.active] at on
    exact ((mem t).mp (cover t on.1 (by omega))).2

end Motion
end Gamelib.Caption
