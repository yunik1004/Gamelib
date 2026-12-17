import Gamelib.Interaction.LightLayer
import Gamelib.Presentation.Captions.Basic
import Gamelib.Time.Runs.Duration
import Gamelib.Time.Runs.Intersection

namespace Gamelib.Caption

/-- Foreground fades follow the caption slot. Background slots use absolute ticks.
The panel sets total reading time. The style can also require one unbroken run. -/
structure LayerStyle where
  shade : Rat
  scene : Rat
  minimum : Rat
  background : List LightLayer := []
  fade : Fade := {}
  opacity : Rat := 1
  minimumRun : Nat := 0
  shadeValid : 0 ≤ shade ∧ shade ≤ 1 := by decide +kernel
  sceneValid : 0 ≤ scene ∧ scene ≤ 1 := by decide +kernel
  opacityValid : 0 ≤ opacity ∧ opacity ≤ 1 := by decide +kernel
  minimumValid : 1 ≤ minimum := by decide +kernel

namespace LayerStyle
variable {C : Type} (s : LayerStyle) (row : Caption C)

def ink : LightLayer :=
  ⟨row.slot,s.shade,s.opacity,s.fade,s.shadeValid,s.opacityValid⟩

def readable (t : Nat) := decide (s.minimum ≤ (s.ink row).ratioAt s.background s.scene t)

def runs := (s.ink row).readableRuns s.background s.scene s.minimum row.slot

theorem runs_spec :
    (s.runs row).Pairwise (fun a b => a.stop < b.start) ∧
      ∀ t, (∃ v ∈ s.runs row, v.active t) ↔ row.slot.active t ∧ s.readable row t := by
  simpa only [runs,readable,s.sceneValid.1,s.sceneValid.2,s.minimumValid,true_and,
    decide_eq_true_eq] using
    (s.ink row).readableRuns_spec s.background s.scene s.minimum row.slot

def accepts (need : Nat) := Window.meetsDuration (s.runs row) need s.minimumRun

/-- Reference rule stated directly on the composited samples. -/
def Enough (need : Nat) :=
  need ≤ ((List.range' row.slot.start (row.slot.stop-row.slot.start)).filter
    (s.readable row)).length ∧
  ∃ start, ∀ t, start ≤ t → t < start+s.minimumRun → row.slot.active t ∧ s.readable row t

theorem accepts_iff (need : Nat) : s.accepts row need ↔ s.Enough row need := by
  obtain ⟨sep,mem⟩ := s.runs_spec row
  exact Window.meetsDuration_iff _ sep _ _ mem _ _

/-- Replace the background stack at each additional sample point. The
primary stack always participates, even when no other points are supplied. -/
def sharedRuns : List (List LightLayer) → List Window
  | [] => s.runs row
  | bg::rest => Window.commonRuns ({s with background := bg}.runs row) (sharedRuns rest)

def visibleAtAll (extra : List (List LightLayer)) (t : Nat) :=
  s.readable row t && extra.all fun bg => {s with background := bg}.readable row t

theorem sharedRuns_spec (extra : List (List LightLayer)) :
    (s.sharedRuns row extra).Pairwise (fun a b => a.stop < b.start) ∧
      ∀ t, (∃ v ∈ s.sharedRuns row extra, v.active t) ↔
        row.slot.active t ∧ s.visibleAtAll row extra t := by
  induction extra with
  | nil => simpa [sharedRuns,visibleAtAll] using s.runs_spec row
  | cons bg rest ih =>
    rw [sharedRuns]
    refine ⟨Window.commonRuns_separated ..,fun t => ?_⟩
    rw [Window.commonRuns_iff,ih.2,(runs_spec {s with background := bg} row).2]
    simp only [visibleAtAll,List.all_cons,Bool.and_eq_true]
    grind

def acceptsAll (extra : List (List LightLayer)) (need : Nat) :=
  Window.meetsDuration (s.sharedRuns row extra) need s.minimumRun

theorem acceptsAll_iff (extra : List (List LightLayer)) (need : Nat) :
    s.acceptsAll row extra need ↔
      need ≤ ((List.range' row.slot.start (row.slot.stop-row.slot.start)).filter
        (s.visibleAtAll row extra)).length ∧
      ∃ start, ∀ t, start ≤ t → t < start+s.minimumRun →
        row.slot.active t ∧ s.visibleAtAll row extra t := by
  obtain ⟨sep,mem⟩ := s.sharedRuns_spec row extra
  exact Window.meetsDuration_iff _ sep _ _ mem _ _

end LayerStyle

end Gamelib.Caption
