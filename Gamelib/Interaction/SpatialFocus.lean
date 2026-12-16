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
end Gamelib
