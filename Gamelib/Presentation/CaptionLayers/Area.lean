import Gamelib.Presentation.CaptionLayers.Style
import Gamelib.Space.Clearance.Region
import Gamelib.Time.Runs.Duration

namespace Gamelib.Caption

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
def accepts (need : Nat) := a.valid && Window.meetsDuration (a.runs row) need a.style.minimumRun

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
    simp only [accepts,ok,Bool.true_and,true_and,
      Window.meetsDuration_iff _ sep _ _ eq,List.all_eq_true,Rect.mem_points]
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

end Gamelib.Caption
