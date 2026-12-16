import Gamelib.Interaction.LightLayer
import Gamelib.Presentation.CaptionSchedule
import Gamelib.Space.Clearance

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

private def meets (need : Nat) (spans : List Window) :=
  need ≤ Window.totalTicks spans && Window.continuous spans s.minimumRun

def accepts (need : Nat) := s.meets need (s.runs row)

/-- Reference rule stated directly on the composited samples. -/
def Enough (need : Nat) :=
  need ≤ ((List.range' row.slot.start (row.slot.stop-row.slot.start)).filter
    (s.readable row)).length ∧
  ∃ start, ∀ t, start ≤ t → t < start+s.minimumRun → row.slot.active t ∧ s.readable row t

theorem accepts_iff (need : Nat) : s.accepts row need ↔ s.Enough row need := by
  obtain ⟨sep,mem⟩ := s.runs_spec row
  simp only [accepts,meets,Enough,Bool.and_eq_true,decide_eq_true_eq,Window.totalTicks_eq _ sep _ _ mem,
    Window.continuous_iff _ sep,mem]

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
  s.meets need (s.sharedRuns row extra)

theorem acceptsAll_iff (extra : List (List LightLayer)) (need : Nat) :
    s.acceptsAll row extra need ↔
      need ≤ ((List.range' row.slot.start (row.slot.stop-row.slot.start)).filter
        (s.visibleAtAll row extra)).length ∧
      ∃ start, ∀ t, start ≤ t → t < start+s.minimumRun →
        row.slot.active t ∧ s.visibleAtAll row extra t := by
  obtain ⟨sep,mem⟩ := s.sharedRuns_spec row extra
  simp only [acceptsAll,meets,Bool.and_eq_true,decide_eq_true_eq,Window.totalTicks_eq _ sep _ _ mem,
    Window.continuous_iff _ sep,mem]

end LayerStyle

/-- Rectangular background effects in back-to-front order above a uniform
stack. The foreground covers the entire test rectangle. -/
structure LayerArea where
  style : LayerStyle
  area : Rect
  effects : List (Rect × LightLayer)

namespace LayerArea
variable {C : Type} (a : LayerArea) (row : Caption C)

def stack (pt : Point2) :=
  a.style.background ++ (a.effects.filter fun e => e.1.contains pt).map Prod.snd

def atPoint (pt : Point2) : LayerStyle := {a.style with background := a.stack pt}

private theorem same {p q : Point2}
    (h : ∀ r ∈ a.effects.map Prod.fst, r.contains p = r.contains q) :
    a.atPoint p = a.atPoint q := by
  have eq : (a.effects.filter fun e => e.1.contains p) =
      (a.effects.filter fun e => e.1.contains q) :=
    List.filter_congr fun e m => h e.1 (List.mem_map_of_mem m)
  simp [atPoint,stack,eq]

private def samples := a.area.samplePoints (a.effects.map Prod.fst)

/-- Shared readable intervals across every pixel. An empty area has no runs. -/
def runs :=
  match a.samples with
  | [] => []
  | p::ps => (a.atPoint p).sharedRuns row (ps.map a.stack)

def valid := decide (0 < a.area.width ∧ 0 < a.area.height)

private theorem positive : a.valid ↔ a.samples ≠ [] := by
  simp only [valid,decide_eq_true_eq]
  constructor
  · intro h empty
    have inside : a.area.contains (a.area.x,a.area.y) := by simp [Rect.contains]; omega
    obtain ⟨p,m,_⟩ := a.area.samplePoints_cover (a.effects.map Prod.fst) inside
    change p ∈ a.samples at m
    simp [empty] at m
  · intro h
    obtain ⟨p,m⟩ := List.exists_mem_of_ne_nil _ h
    have := Rect.samplePoints_inside m
    simp [Rect.contains] at this
    omega

theorem runs_spec :
    (a.runs row).Pairwise (fun u v => u.stop < v.start) ∧
      ∀ t, (∃ w ∈ a.runs row, w.active t) ↔ row.slot.active t ∧ a.valid ∧
        ∀ pt, a.area.contains pt → (a.atPoint pt).readable row t := by
  unfold runs
  cases h : a.samples with
  | nil => simp [positive,h]
  | cons p ps =>
    obtain ⟨sep,mem⟩ := (a.atPoint p).sharedRuns_spec row (ps.map a.stack)
    refine ⟨sep,fun t => ?_⟩
    rw [mem]
    have cover : (∀ q ∈ a.samples, (a.atPoint q).readable row t) ↔
        ∀ pt, a.area.contains pt → (a.atPoint pt).readable row t := by
      constructor
      · intro all pt inside
        obtain ⟨q,m,_,_,eq⟩ := a.area.samplePoints_cover (a.effects.map Prod.fst) inside
        rw [← a.same eq]
        exact all q m
      · exact fun all q m => all q (Rect.samplePoints_inside m)
    rw [← cover,positive,h]
    simp [LayerStyle.visibleAtAll,List.all_eq_true,atPoint]

/-- Reject empty areas even for a zero reading budget. -/
def accepts (need : Nat) := a.valid && a.style.meets need (a.runs row)

theorem accepts_iff (need : Nat) :
    a.accepts row need ↔ a.valid ∧
      need ≤ ((List.range' row.slot.start (row.slot.stop-row.slot.start)).filter fun t =>
        a.area.points.all fun pt => (a.atPoint pt).readable row t).length ∧
      ∃ start, ∀ t, start ≤ t → t < start+a.style.minimumRun →
        row.slot.active t ∧ ∀ pt, a.area.contains pt → (a.atPoint pt).readable row t := by
  obtain ⟨sep,mem⟩ := a.runs_spec row
  by_cases ok : a.valid
  · have eq (t) : (∃ w ∈ a.runs row, w.active t) ↔ row.slot.active t ∧
        (a.area.points.all fun pt => (a.atPoint pt).readable row t) := by
      simp [mem,ok,List.all_eq_true,Rect.mem_points]
    simp only [accepts,LayerStyle.meets,ok,Bool.true_and,true_and,Bool.and_eq_true,
      decide_eq_true_eq,Window.totalTicks_eq _ sep _ _ eq,Window.continuous_iff _ sep,mem]
  · simp [accepts,ok]

def ratio (t : Nat) (pt : Point2) :=
  (a.style.ink row).ratioAt (a.stack pt) a.style.scene t

private def failure (t : Nat) (pt : Point2) :=
  let r := a.ratio row t pt
  if r < a.style.minimum then some r else none

/-- First low-contrast pixel in row order at the requested tick.
This samples the foreground even outside the slot, where its opacity is zero. -/
def firstFailure (t : Nat) :=
  a.area.firstRegionIssue (a.effects.map Prod.fst) (a.failure row t)

theorem firstFailure_spec (t : Nat) :
    match a.firstFailure row t with
    | none => ∀ p, a.area.contains p → a.style.minimum ≤ a.ratio row t p
    | some (p,r) => a.area.contains p ∧ a.ratio row t p = r ∧ r < a.style.minimum ∧
        ∀ q, a.area.contains q → Rect.beforePixel q p → a.style.minimum ≤ a.ratio row t q := by
  have stable : Rect.RegionTest (a.effects.map Prod.fst) (fun pt => (a.failure row t pt).isNone) := by
    intro p q eq
    have stacks : a.stack p = a.stack q := congrArg LayerStyle.background (a.same eq)
    have sameRatio : a.ratio row t p = a.ratio row t q := by unfold ratio; rw [stacks]
    dsimp only [failure]
    rw [sameRatio]
  have spec := a.area.firstRegionIssue_spec _ (a.failure row t) stable
  unfold firstFailure
  cases h : a.area.firstRegionIssue (a.effects.map Prod.fst) (a.failure row t) <;>
    rw [h] at spec <;> simp [failure] at spec ⊢ <;> grind

end LayerArea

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

def accepts (need : Nat) := m.valid && m.field.style.meets need (m.runs row)

private def checkBudget (mask : GlyphMask) (r : Caption C) (need : Nat) :=
  mask.valid && mask.field.style.meets need (mask.intersect r mask.patches)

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
    simp only [accepts,LayerStyle.meets,m.valid_iff.mpr ok,ok,Bool.true_and,true_and,
      Bool.and_eq_true,decide_eq_true_eq,Window.totalTicks_eq _ sep _ _ eq,
      Window.continuous_iff _ sep,mem]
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

namespace Panel
variable {C T : Type} (p : Panel C T) (style : Caption C → LayerStyle)

/-- Row predicate for retimeWhere and minimumWhere. -/
def layerRule (row : Caption C) := (style row).accepts row (p.ticks row.content)

/-- Return failing rows in input order, retaining each readable interval. -/
def layerIssues (rows : List (Caption C)) :=
  rows.filterMap fun row =>
    let s := style row
    let spans := s.runs row
    if s.meets (p.ticks row.content) spans
    then none else some (row,spans)

theorem layerIssues_empty (rows : List (Caption C)) :
    p.layerIssues style rows = [] ↔ rows.all (p.layerRule style) := by
  simp only [layerIssues,List.filterMap_eq_nil_iff,List.all_eq_true,layerRule,LayerStyle.accepts]
  apply forall_congr'
  intro r
  split <;> grind

/-- Reserve lines for the whole slot, including any unreadable intervals. -/
def checkLayers (rows : List (Caption C)) (width : Nat) :=
  p.check rows width && rows.all (p.layerRule style)

theorem checkLayers_iff (rows : List (Caption C)) (width : Nat) :
    p.checkLayers style rows width ↔ p.Fits rows width ∧
      ∀ r ∈ rows, (style r).Enough r (p.ticks r.content) := by
  simp only [checkLayers,Bool.and_eq_true,check_iff,List.all_eq_true,layerRule,LayerStyle.accepts_iff]

end Panel
end Gamelib.Caption
