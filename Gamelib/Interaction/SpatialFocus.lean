import Gamelib.Interaction.SpatialFocus.Basic

/-! Select focus targets by a center cone or wrap along a center line. -/

namespace Gamelib
open Analog

namespace Analog.Heading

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

namespace Panel
variable {I S P A K : Type} (p : Panel I S P A) (scope : S → I → Bool) (s : S)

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
  have spec := minOn?_filter_spec (fun w : I × Rect => src.focusDistance w.2)
    (fun w => d.ahead src w.2) (p.focusFrames scope s)
  unfold spatialTarget nearestFrame
  cases hit : ((p.focusFrames scope s).filter fun w => d.ahead src w.2).minOn?
      (fun w => src.focusDistance w.2) <;> rw [hit] at spec <;> exact spec

/-- Among eligible frames at the minimum distance, choose the first in declaration order. -/
theorem spatialTarget_first {src : Rect} {d : Heading} {w : I × Rect}
    (hit : p.spatialTarget scope s src d = some w) :
    (p.focusFrames scope s).find? (fun v =>
      d.ahead src v.2 && src.focusDistance v.2 == src.focusDistance w.2) = some w := by
  unfold spatialTarget nearestFrame at hit
  simpa [List.find?_filter,Bool.beq_eq_decide_eq] using minOn?_first hit

/-- Build movement edges for the current screen. Keys without a destination
produce no edge, so normal activation handling still applies. -/
def spatialMoves (bindings : List (K × Heading)) : Transitions I K :=
  p.directionalMoves scope s nearestFrame bindings

theorem mem_spatialMoves (bindings : List (K × Heading)) (e : Edge I K) :
    e ∈ p.spatialMoves scope s bindings ↔
      ∃ d src dst, (e.action,d) ∈ bindings ∧ (e.source,src) ∈ p.focusFrames scope s ∧
        p.spatialTarget scope s src d = some (e.target,dst) := by
  exact p.mem_directionalMoves scope s nearestFrame bindings e

/-- Recompute geometric moves and the modal scope together on each screen. -/
def spatialPlan (bindings : List (K × Heading)) (activate : S → I → K → Option A)
    (restore : S → I → A → S → I := fun _ i _ _ => i) : FocusPlan I S K A :=
  p.directionalPlan scope nearestFrame bindings activate restore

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

variable [DecidableEq I] [DecidableEq K] {E : Type} (game : System S A E)
  (bindings : List (K × Heading)) (activate : S → I → K → Option A)
  (restore : S → I → A → S → I)

/-- A bound geometric target takes priority over activation, leaves the game
state unchanged and emits no signals. -/
theorem spatialPlan_step (ids : (p.widgets.map Widget.id).Nodup)
    (keys : (bindings.map Prod.fst).Nodup)
    {i j : I} {src dst : Rect} {k : K} {d : Heading}
    (live : (i,src) ∈ p.focusFrames scope s) (bound : (k,d) ∈ bindings)
    (hit : p.spatialTarget scope s src d = some (j,dst)) :
    p.focusStep game (p.spatialPlan scope bindings activate restore) (s,i) k =
      .ok ⟨(s,j),[]⟩ := by
  have spec := p.spatialTarget_spec scope s src d
  rw [hit] at spec
  exact p.directionalPlan_step scope s nearestFrame game bindings activate restore ids keys live bound hit spec.1

end Panel

namespace Analog.Heading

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
  p.directionalMoves scope s wrappedFrame bindings

theorem mem_wrappedMoves (bindings : List (K × Heading)) (e : Edge I K) :
    e ∈ p.wrappedMoves scope s bindings ↔
      ∃ d src dst, (e.action,d) ∈ bindings ∧ (e.source,src) ∈ p.focusFrames scope s ∧
        p.wrappedTarget scope s src d = some (e.target,dst) := by
  exact p.mem_directionalMoves scope s wrappedFrame bindings e

/-- Recompute cyclic rows, columns and diagonals whenever the screen changes. -/
def wrappedPlan (bindings : List (K × Heading)) (activate : S → I → K → Option A)
    (restore : S → I → A → S → I := fun _ i _ _ => i) : FocusPlan I S K A :=
  p.directionalPlan scope wrappedFrame bindings activate restore

variable [DecidableEq I] [DecidableEq K] {E : Type} (game : System S A E)
  (bindings : List (K × Heading)) (activate : S → I → K → Option A)
  (restore : S → I → A → S → I)

/-- A bound geometric target takes priority over activation, leaves the game
state unchanged and emits no signals. -/
theorem wrappedPlan_step (ids : (p.widgets.map Widget.id).Nodup)
    (keys : (bindings.map Prod.fst).Nodup)
    {i j : I} {src dst : Rect} {k : K} {d : Heading}
    (live : (i,src) ∈ p.focusFrames scope s) (bound : (k,d) ∈ bindings)
    (hit : p.wrappedTarget scope s src d = some (j,dst)) :
    p.focusStep game (p.wrappedPlan scope bindings activate restore) (s,i) k =
      .ok ⟨(s,j),[]⟩ := by
  have spec := p.wrappedTarget_spec scope s src d
  rw [hit] at spec
  exact p.directionalPlan_step scope s wrappedFrame game bindings activate restore ids keys live bound hit spec.1

/-- Replaying opposite keys on a built controller restores the original focus
and game state without emitting signals. Only the source needs a unique center. -/
theorem wrappedPlan_roundTrip {start : I} {ui : System (S × I) K E}
    (built : p.controller game (p.wrappedPlan scope bindings activate restore) start = .ok ui)
    (keys : (bindings.map Prod.fst).Nodup)
    {i j : I} {src dst : Rect} {k back : K} {d : Heading}
    (live : (i,src) ∈ p.focusFrames scope s)
    (unique : ∀ v ∈ p.focusFrames scope s, d.projection v.2 = d.projection src →
      d.clockwise90.projection v.2 = d.clockwise90.projection src → v = (i,src))
    (bound : (k,d) ∈ bindings) (reverse : (back,d.opposite) ∈ bindings)
    (hit : p.wrappedTarget scope s src d = some (j,dst)) :
    ui.runFrom (s,i) [k,back] = some ⟨(s,i),[]⟩ := by
  unfold controller at built
  split at built
  · contradiction
  rename_i valid
  simp [Panel.valid] at valid
  split at built
  · cases built
    have spec := p.wrappedTarget_spec scope s src d
    rw [hit] at spec
    have rev := p.wrappedTarget_reverse scope s (src := (i,src)) (dst := (j,dst))
      (d := d) live unique hit
    have first := p.wrappedPlan_step scope s game bindings activate restore valid.1 keys live bound hit
    have last := p.wrappedPlan_step scope s game bindings activate restore valid.1 keys
      (i := j) (src := dst) spec.1 reverse rev
    simp [System.runFrom,first,last,Except.toOption]
  · contradiction

end Panel
end Gamelib
