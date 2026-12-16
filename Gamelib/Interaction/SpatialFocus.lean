import Gamelib.Interaction.Focus
import Gamelib.Interaction.Stick

namespace Gamelib
open Analog

namespace Analog.Heading

/-- Project the doubled frame center along a heading. Screen y increases down. -/
def projection (d : Heading) (r : Rect) : Int :=
  let x : Int := ↑(2*r.x + r.width)
  let y : Int := ↑(2*r.y + r.height)
  match d with
  | .east => x
  | .west => -x
  | .north => -y
  | .south => y
  | .northEast => x-y
  | .northWest => -x-y
  | .southEast => x+y
  | .southWest => y-x

def clockwise90 : Heading → Heading
  | .east => .south
  | .south => .west
  | .west => .north
  | .north => .east
  | .northEast => .southEast
  | .southEast => .southWest
  | .southWest => .northWest
  | .northWest => .northEast

/-- The closed 90 degree cone in front of the source excludes coincident centers. -/
def ahead (d : Heading) (src dst : Rect) : Bool :=
  let forward := d.projection dst - d.projection src
  let side := d.clockwise90.projection dst - d.clockwise90.projection src
  decide (0 < forward ∧ side.natAbs ≤ forward.toNat)

theorem ahead_strict {d : Heading} {src dst : Rect} (h : d.ahead src dst) :
    d.projection src < d.projection dst := by
  simp only [ahead,decide_eq_true_eq] at h
  omega

end Analog.Heading

/-- Four times squared center distance, including half-pixel differences. -/
def Rect.focusDistance (src dst : Rect) :=
  (Heading.east.projection dst - Heading.east.projection src).natAbs ^ 2 +
  (Heading.south.projection dst - Heading.south.projection src).natAbs ^ 2

namespace Panel
variable {I S P A K : Type} (p : Panel I S P A) (scope : S → I → Bool) (s : S)

/-- Use the original content frames, before clipping to a scroll window. -/
def focusFrames :=
  ((p.shown s).filter fun w => w.enabled s && scope s w.id).map fun w => (w.id,w.frame)

private def nearestFrame (frames : List (I × Rect)) (src : Rect) (d : Heading) :=
  (frames.filter fun w => d.ahead src w.2).minOn? fun w => src.focusDistance w.2

/-- Select the nearest eligible center. Ties follow widget declaration order. -/
def spatialTarget (src : Rect) (d : Heading) :=
  nearestFrame (p.focusFrames scope s) src d

theorem spatialTarget_spec (src : Rect) (d : Heading) :
    match p.spatialTarget scope s src d with
    | none => ∀ w ∈ p.focusFrames scope s, d.ahead src w.2 = false
    | some w => w ∈ p.focusFrames scope s ∧ d.ahead src w.2 ∧
      ∀ v ∈ p.focusFrames scope s, d.ahead src v.2 →
        src.focusDistance w.2 ≤ src.focusDistance v.2 := by
  unfold spatialTarget
  cases h : nearestFrame (p.focusFrames scope s) src d with
  | none =>
    unfold nearestFrame at h
    intro w mem
    cases yes : d.ahead src w.2 with
    | false => rfl
    | true =>
      have hit := List.isSome_minOn?_of_mem (f := fun v : I × Rect => src.focusDistance v.2)
        ((List.mem_filter (p := fun v : I × Rect => d.ahead src v.2)).mpr ⟨mem,yes⟩)
      simp [h] at hit
  | some w =>
    unfold nearestFrame at h
    obtain ⟨mem,yes⟩ := List.mem_filter.mp (List.minOn?_mem h)
    refine ⟨mem,yes,fun v mv ok => ?_⟩
    have best := List.apply_get_minOn?_le_of_mem (f := fun v : I × Rect => src.focusDistance v.2)
      ((List.mem_filter (p := fun v : I × Rect => d.ahead src v.2)).mpr ⟨mv,ok⟩)
    rw [Option.get_of_eq_some _ h] at best
    exact best

/-- Build movement edges for the current screen. Keys without a destination
produce no edge, so normal activation handling still applies. -/
def spatialMoves (bindings : List (K × Heading)) : Transitions I K :=
  let frames := p.focusFrames scope s
  frames.flatMap fun src => bindings.filterMap fun (key,d) =>
    (nearestFrame frames src.2 d).map fun dst => ⟨src.1,key,dst.1⟩

theorem mem_spatialMoves (bindings : List (K × Heading)) (e : Edge I K) :
    e ∈ p.spatialMoves scope s bindings ↔
      ∃ d src dst, (e.action,d) ∈ bindings ∧ (e.source,src) ∈ p.focusFrames scope s ∧
        p.spatialTarget scope s src d = some (e.target,dst) := by
  cases e
  simp [spatialMoves,spatialTarget,Option.map_eq_some_iff]
  grind

/-- Recompute geometric moves and the modal scope together on each screen. -/
def spatialPlan (bindings : List (K × Heading)) (activate : S → I → K → Option A)
    (restore : S → I → A → S → I := fun _ i _ _ => i) : FocusPlan I S K A where
  moves ctx := p.spatialMoves scope ctx bindings
  inScope := scope
  activate := activate
  restore := restore

theorem focusFrames_iff (id : I) (r : Rect) :
    (id,r) ∈ p.focusFrames scope s ↔ ∃ w ∈ p.widgets,
      w.id = id ∧ w.frame = r ∧ w.visible s ∧ w.enabled s ∧ scope s id := by
  simp [focusFrames,shown]
  grind

/-- Every generated move stays in scope and advances along its bound heading. -/
theorem spatialMoves_step [DecidableEq I] [DecidableEq K]
    (bindings : List (K × Heading)) {i j : I} {key : K}
    (hit : (p.spatialMoves scope s bindings).step i key = some j) :
    ∃ d src dst, (key,d) ∈ bindings ∧ (i,src) ∈ p.focusFrames scope s ∧
      (j,dst) ∈ p.focusFrames scope s ∧ d.projection src < d.projection dst := by
  unfold Transitions.step at hit
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have keys := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq] at keys
  obtain ⟨rfl,rfl⟩ := keys
  obtain ⟨d,src,dst,bound,mem,target⟩ :=
    (p.mem_spatialMoves scope s bindings e).mp (List.mem_of_find?_eq_some found)
  have spec := p.spatialTarget_spec scope s src d
  rw [target] at spec
  exact ⟨d,src,dst,bound,mem,spec.1,Heading.ahead_strict spec.2.1⟩

end Panel

namespace Analog.Heading

/-- Turn through 180 degrees. -/
def opposite (d : Heading) := d.clockwise90.clockwise90

theorem opposite_projection (d : Heading) (r : Rect) :
    d.opposite.projection r = -d.projection r := by
  cases d <;> simp [opposite,clockwise90,projection] <;> omega

/-- A distinct center on the same horizontal, vertical or diagonal line. -/
def aligned (d : Heading) (src dst : Rect) : Prop :=
  d.clockwise90.projection dst = d.clockwise90.projection src ∧
  d.projection dst ≠ d.projection src

instance (d : Heading) (src dst : Rect) : Decidable (d.aligned src dst) := by
  unfold aligned
  infer_instance

theorem opposite_aligned (d : Heading) (src dst : Rect) :
    d.opposite.aligned src dst ↔ d.aligned src dst := by
  change (d.clockwise90.opposite.projection dst = d.clockwise90.opposite.projection src ∧
    d.opposite.projection dst ≠ d.opposite.projection src) ↔ _
  simp [opposite_projection,aligned]

end Analog.Heading

namespace Panel
variable {I S P A K : Type} (p : Panel I S P A) (scope : S → I → Bool) (s : S)

private def firstAlong (frames : List (I × Rect)) (d : Heading) :=
  frames.minOn? fun w => d.projection w.2

private theorem firstAlong_spec (frames : List (I × Rect)) (d : Heading) :
    match firstAlong frames d with
    | none => ∀ w, w ∉ frames
    | some w => w ∈ frames ∧ ∀ v ∈ frames, d.projection w.2 ≤ d.projection v.2 := by
  unfold firstAlong
  split
  next h =>
    intro w mem
    have hit := List.isSome_minOn?_of_mem (f := fun v : I × Rect => d.projection v.2) mem
    simp [h] at hit
  next w h =>
    refine ⟨List.minOn?_mem h, fun v mem => ?_⟩
    have best := List.apply_get_minOn?_le_of_mem (f := fun v : I × Rect => d.projection v.2) mem
    rw [Option.get_of_eq_some _ h] at best
    exact best

private def wrappedFrame (frames : List (I × Rect)) (src : Rect) (d : Heading) :=
  let line := frames.filter fun w => decide (d.aligned src w.2)
  let ahead := line.filter fun w => decide (d.projection src < d.projection w.2)
  firstAlong ahead d <|> firstAlong line d

/-- Move to the next center on the line, wrapping to the first at the end.
Ties follow declaration order. A lone center has no destination. -/
def wrappedTarget (src : Rect) (d : Heading) :=
  wrappedFrame (p.focusFrames scope s) src d

/-- A forward move skips no center. A wrap starts at the maximum and ends at the minimum. -/
theorem wrappedTarget_spec (src : Rect) (d : Heading) :
    match p.wrappedTarget scope s src d with
    | none => ∀ v ∈ p.focusFrames scope s, ¬d.aligned src v.2
    | some w => w ∈ p.focusFrames scope s ∧ d.aligned src w.2 ∧
      ∀ v ∈ p.focusFrames scope s, d.aligned src v.2 →
        (d.projection src < d.projection v.2 → d.projection w.2 ≤ d.projection v.2) ∧
        (d.projection w.2 < d.projection src →
          d.projection v.2 ≤ d.projection src ∧ d.projection w.2 ≤ d.projection v.2) := by
  let line := (p.focusFrames scope s).filter fun w => decide (d.aligned src w.2)
  let front := line.filter fun w => decide (d.projection src < d.projection w.2)
  have f := firstAlong_spec front d
  have l := firstAlong_spec line d
  unfold wrappedTarget wrappedFrame
  cases hf : firstAlong front d <;> rw [hf] at f
  · cases hl : firstAlong line d <;> rw [hl] at l <;>
      simp only [front,line,List.mem_filter,decide_eq_true_eq] at f l hf hl <;>
      simp only [hf,hl,Option.orElse_eq_orElse] <;> grind
  · simp only [front,line,List.mem_filter,decide_eq_true_eq] at f hf
    simp only [hf,Option.orElse_eq_orElse]
    grind

/-- On an unchanged screen, the opposite direction returns to the source
if no other eligible widget shares its center. -/
theorem wrappedTarget_reverse {src dst : I × Rect} {d : Heading}
    (live : src ∈ p.focusFrames scope s)
    (unique : ∀ v ∈ p.focusFrames scope s, d.projection v.2 = d.projection src.2 →
      d.clockwise90.projection v.2 = d.clockwise90.projection src.2 → v = src)
    (hit : p.wrappedTarget scope s src.2 d = some dst) :
    p.wrappedTarget scope s dst.2 d.opposite = some src := by
  have forward := p.wrappedTarget_spec scope s src.2 d
  rw [hit] at forward
  obtain ⟨_,⟨side,distinct⟩,best⟩ := forward
  have back := p.wrappedTarget_spec scope s dst.2 d.opposite
  cases h : p.wrappedTarget scope s dst.2 d.opposite with
  | none =>
    rw [h] at back
    exact absurd ⟨side.symm,Ne.symm distinct⟩
      (fun a => back src live ((d.opposite_aligned _ _).mpr a))
  | some v =>
    rw [h] at back
    simp only [Heading.opposite_aligned,Heading.opposite_projection] at back
    obtain ⟨mem,⟨same,other⟩,least⟩ := back
    have bounds := least src live ⟨side.symm,Ne.symm distinct⟩
    apply congrArg some
    refine unique v mem ?_ (same.trans side)
    apply Classical.byContradiction
    intro diff
    have skip := best v mem ⟨same.trans side,diff⟩
    omega

/-- Generate one edge per source and binding with a distinct aligned destination. -/
def wrappedMoves (bindings : List (K × Heading)) : Transitions I K :=
  let frames := p.focusFrames scope s
  frames.flatMap fun src => bindings.filterMap fun (key,d) =>
    (wrappedFrame frames src.2 d).map fun dst => ⟨src.1,key,dst.1⟩

theorem mem_wrappedMoves (bindings : List (K × Heading)) (e : Edge I K) :
    e ∈ p.wrappedMoves scope s bindings ↔
      ∃ d src dst, (e.action,d) ∈ bindings ∧ (e.source,src) ∈ p.focusFrames scope s ∧
        p.wrappedTarget scope s src d = some (e.target,dst) := by
  cases e
  simp [wrappedMoves,wrappedTarget,Option.map_eq_some_iff]
  grind

/-- Recompute cyclic rows, columns and diagonals whenever the screen changes. -/
def wrappedPlan (bindings : List (K × Heading)) (activate : S → I → K → Option A)
    (restore : S → I → A → S → I := fun _ i _ _ => i) : FocusPlan I S K A where
  moves ctx := p.wrappedMoves scope ctx bindings
  inScope := scope
  activate := activate
  restore := restore

end Panel
end Gamelib
