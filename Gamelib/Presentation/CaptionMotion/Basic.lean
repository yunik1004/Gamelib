import Gamelib.Presentation.CaptionLayers.Mask
import Gamelib.Time.Runs.Duration
import Gamelib.Time.Settings.Basic
import Gamelib.Time.Settings.Windows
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
def firstInvalid := Timed.firstFailureWithin? m.initial m.changes
  (fun mask part => if mask.valid then none else some part.start) row.slot (by
    intro mask part t hit
    split at hit
    · cases hit
    · cases hit
      simp [Window.active,part.ordered])

theorem firstInvalid_spec :
    match m.firstInvalid row with
    | none => ∀ t, row.slot.active t → (m.frame t).Valid
    | some t => row.slot.active t ∧ ¬(m.frame t).Valid ∧
        ∀ u, row.slot.active u → u < t → (m.frame u).Valid := by
  unfold firstInvalid Timed.firstFailureWithin? frame
  refine Timed.firstFailure_spec m.initial m.changes
    (fun mask part => if mask.valid then none else some part.start) (fun mask _ => mask.Valid) ?_ row.slot
  intro mask s
  by_cases h : mask.valid
  · simp [h,mask.valid_iff.mp h]
  · simp [h,← GlyphMask.valid_iff,Window.active,s.ordered]
    omega

def accepts (need : Nat) :=
  (m.firstInvalid row).isNone &&
    Window.meetsDuration (m.runs row) need m.minimumRun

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
  simp only [accepts,Bool.and_eq_true,Window.meetsDuration_iff _ sep _ _ eq,beq_iff_eq]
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
