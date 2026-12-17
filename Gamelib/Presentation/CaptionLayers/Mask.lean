import Gamelib.Presentation.CaptionLayers.Area
import Gamelib.Time.Runs.Duration
import Gamelib.Time.Runs.Intersection

namespace Gamelib.Caption

/-- A rectangle of constant nonzero glyph coverage in screen pixels.
Omit fully transparent pixels from the mask. -/
structure InkPatch where
  rect : Rect
  coverage : Rat := 1
  valid : 0 < coverage ∧ coverage ≤ 1 := by decide +kernel
  deriving Repr

/-- The renderer supplies a mask for one laid-out caption. -/
structure GlyphMask where
  field : LayerArea
  patches : List InkPatch

namespace GlyphMask
variable {C : Type} (m : GlyphMask) (row : Caption C)

def Valid :=
  m.patches ≠ [] ∧ (∀ p ∈ m.patches, m.field.area.fits p.rect) ∧
    m.patches.Pairwise (fun p q => p.rect.overlaps q.rect = false)

def valid := !m.patches.isEmpty && m.patches.all (fun p => m.field.area.fits p.rect) &&
  decide (m.patches.Pairwise (fun p q => p.rect.overlaps q.rect = false))

theorem valid_iff : m.valid ↔ m.Valid := by
  simp [valid,Valid,List.all_eq_true,and_assoc]

/-- A later row or a patch farther right in the same horizontal strip. -/
def precedes (p q : InkPatch) : Bool :=
  p.rect.y + p.rect.height ≤ q.rect.y ||
    (p.rect.y == q.rect.y && p.rect.height == q.rect.height &&
      p.rect.x + p.rect.width ≤ q.rect.x)

private theorem precedes_trans {p q r : InkPatch} (a : precedes p q) (b : precedes q r) :
    precedes p r := by
  simp [precedes] at *
  omega

theorem precedes_disjoint {p q : InkPatch} (h : precedes p q) :
    p.rect.overlaps q.rect = false := by
  simp [precedes,Rect.overlaps] at *
  omega

/-- Adjacent comparisons suffice to certify strip order. -/
def ordered : List InkPatch → Bool
  | a::b::ps => precedes a b && ordered (b::ps)
  | _ => true

theorem ordered_iff (ps : List InkPatch) :
    ordered ps ↔ ps.Pairwise (fun p q => precedes p q) := by
  induction ps with
  | nil => simp [ordered]
  | cons a ps ih =>
    cases ps with
    | nil => simp [ordered]
    | cons b ps =>
      rw [ordered,Bool.and_eq_true,List.pairwise_cons,ih]
      constructor
      · rintro ⟨ab,rest⟩
        refine ⟨?_,rest⟩
        intro p m
        rcases List.mem_cons.mp m with rfl | tail
        · exact ab
        exact precedes_trans ab ((List.pairwise_cons.mp rest).1 p tail)
      · exact fun h => ⟨h.1 b (by simp),h.2⟩

private def checkMask (mask : GlyphMask) :=
  !mask.patches.isEmpty && mask.patches.all (fun p => mask.field.area.fits p.rect) &&
    (ordered mask.patches ||
      decide (mask.patches.Pairwise (fun p q => p.rect.overlaps q.rect = false)))

@[csimp] private theorem valid_fast : valid = checkMask := by
  funext mask
  by_cases h : ordered mask.patches
  · have sep := ((ordered_iff _).mp h).imp (fun e => precedes_disjoint e)
    simp [valid,checkMask,sep,h]
  · simp [valid,checkMask,h]

/-- Coverage multiplies foreground opacity before applying the caption fade. -/
def patchArea (p : InkPatch) : LayerArea :=
  let s := m.field.style
  {m.field with area := p.rect, style := {s with
    opacity := s.opacity * p.coverage
    opacityValid := by
      have lo := Rat.le_of_lt p.valid.1
      have hi := Rat.mul_le_mul_of_nonneg_right s.opacityValid.2 lo
      rw [Rat.one_mul] at hi
      exact ⟨Rat.mul_nonneg s.opacityValid.1 lo,Rat.le_trans hi p.valid.2⟩}}

private def intersect : List InkPatch → List Window
  | [] => [row.slot]
  | p::ps => Window.commonRuns ((m.patchArea p).runs row) (intersect ps)

-- Consume patches from the end to preserve the original intersection order.
-- Once no ticks remain, no earlier patch can restore them.
private def accumulate (acc : List Window) (ps : List InkPatch) : List Window :=
  if acc.isEmpty then []
  else match ps with
  | [] => acc
  | p::rest => accumulate (Window.commonRuns ((m.patchArea p).runs row) acc) rest

private theorem accumulate_append (acc : List Window) (xs ys : List InkPatch) :
    m.accumulate row acc (xs ++ ys) =
      m.accumulate row (m.accumulate row acc xs) ys := by
  induction xs generalizing acc with
  | nil =>
    have eq : m.accumulate row acc [] = acc := by cases acc <;> simp [accumulate]
    rw [eq,List.nil_append]
  | cons p xs ih =>
    cases acc with
    | nil => cases ys <;> simp [accumulate]
    | cons a as =>
      simp only [List.cons_append,accumulate,List.isEmpty_cons,Bool.false_eq_true,ite_false]
      exact ih _

private def intersectFast (mask : GlyphMask) (r : Caption C) (ps : List InkPatch) :=
  mask.accumulate r [r.slot] ps.reverse

@[csimp] private theorem intersect_fast : @intersect = @intersectFast := by
  funext C mask r ps
  unfold intersectFast
  induction ps with
  | nil => simp [intersect,accumulate]
  | cons p ps ih =>
    rw [List.reverse_cons,accumulate_append,← ih,intersect]
    cases mask.intersect r ps with
    | nil => simp [accumulate]
    | cons a as =>
      rw [accumulate]
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
      generalize Window.commonRuns _ _ = ws
      cases ws <;> simp [accumulate]

/-- An invalid mask has no readable runs. -/
def runs := if m.valid then m.intersect row m.patches else []

private theorem intersect_iff (ps : List InkPatch)
    (fits : ∀ p ∈ ps, m.field.area.fits p.rect) (t : Nat) :
    (∃ w ∈ m.intersect row ps, w.active t) ↔ row.slot.active t ∧
      ∀ p ∈ ps, ∀ pt, p.rect.contains pt → ((m.patchArea p).atPoint pt).readable row t := by
  induction ps with
  | nil => simp [intersect]
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp fits
    have ok : (m.patchArea p).valid := by
      simp [LayerArea.valid,patchArea]
      simp [Rect.fits] at head
      grind
    rw [intersect,Window.commonRuns_iff,((m.patchArea p).runs_spec row).2,ih tail]
    simp only [ok,true_and,List.forall_mem_cons]
    change (_ ∧ ∀ pt, p.rect.contains pt → _) ∧ _ ↔ _
    grind

theorem runs_spec :
    (m.runs row).Pairwise (fun u v => u.stop < v.start) ∧
      ∀ t, (∃ w ∈ m.runs row, w.active t) ↔ row.slot.active t ∧ m.Valid ∧
        ∀ p ∈ m.patches, ∀ pt, p.rect.contains pt →
          ((m.patchArea p).atPoint pt).readable row t := by
  unfold runs
  split
  · rename_i h
    have ok := m.valid_iff.mp h
    constructor
    · cases m.patches with
      | nil => simp [intersect]
      | cons p ps => exact Window.commonRuns_separated ..
    · intro t
      rw [intersect_iff _ _ _ ok.2.1]
      simp only [ok,true_and]
  · rename_i h
    simp [← valid_iff,h]

def accepts (need : Nat) := m.valid && Window.meetsDuration (m.runs row) need m.field.style.minimumRun

private def checkBudget (mask : GlyphMask) (r : Caption C) (need : Nat) :=
  mask.valid && Window.meetsDuration (mask.intersect r mask.patches) need mask.field.style.minimumRun

@[csimp] private theorem accepts_fast : @accepts = @checkBudget := by
  funext C mask r need
  cases h : mask.valid <;> simp [accepts,checkBudget,h,runs]

theorem accepts_iff (need : Nat) :
    m.accepts row need ↔ m.Valid ∧
      need ≤ ((List.range' row.slot.start (row.slot.stop-row.slot.start)).filter fun t =>
        m.patches.all fun p => p.rect.points.all fun pt =>
          ((m.patchArea p).atPoint pt).readable row t).length ∧
      ∃ start, ∀ t, start ≤ t → t < start+m.field.style.minimumRun →
        row.slot.active t ∧ ∀ p ∈ m.patches, ∀ pt, p.rect.contains pt →
          ((m.patchArea p).atPoint pt).readable row t := by
  obtain ⟨sep,mem⟩ := m.runs_spec row
  by_cases ok : m.Valid
  · have eq (t) : (∃ w ∈ m.runs row, w.active t) ↔ row.slot.active t ∧
        (m.patches.all fun p => p.rect.points.all fun pt =>
          ((m.patchArea p).atPoint pt).readable row t) := by
      simp [mem,ok,List.all_eq_true,Rect.mem_points]
    simp only [accepts,m.valid_iff.mpr ok,ok,Bool.true_and,true_and,
      Window.meetsDuration_iff _ sep _ _ eq,List.all_eq_true,Rect.mem_points]
  · simp [accepts,valid_iff,ok]

/-- Report the first failing pixel in each patch in mask order.
An invalid mask has no report. A valid mask can have an empty report. -/
def failures (t : Nat) : Option (List (Point2 × Rat)) :=
  if m.valid then some (m.patches.filterMap fun p => (m.patchArea p).firstFailure row t)
  else none

theorem failures_empty_iff (t : Nat) :
    m.failures row t = some [] ↔ m.Valid ∧
      ∀ p ∈ m.patches, ∀ pt, p.rect.contains pt →
        ((m.patchArea p).atPoint pt).readable row t := by
  have check (p : InkPatch) :
      (m.patchArea p).firstFailure row t = none ↔
        ∀ pt, p.rect.contains pt → ((m.patchArea p).atPoint pt).readable row t := by
    have spec := (m.patchArea p).firstFailure_spec row t
    have eq (pt : Point2) : ((m.patchArea p).atPoint pt).readable row t ↔
        (m.patchArea p).style.minimum ≤ (m.patchArea p).ratio row t pt :=
      decide_eq_true_iff
    simp only [eq]
    cases h : (m.patchArea p).firstFailure row t with
    | none => rw [h] at spec; exact iff_of_true rfl spec
    | some v =>
      obtain ⟨pt,r⟩ := v
      rw [h] at spec
      obtain ⟨inside,ratio,lt,_⟩ := spec
      apply iff_of_false (by simp)
      intro all
      have := all pt inside
      grind
  simp [failures,valid_iff,List.filterMap_eq_nil_iff,check]

end GlyphMask

end Gamelib.Caption
