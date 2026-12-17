import Gamelib.Interaction.SpatialFocus.Beam

/-! Move focus between widgets whose projected spans overlap across the direction of travel. -/

namespace Gamelib.Panel
open Analog

variable {I S P A K : Type} (p : Panel I S P A) (scope : S → I → Bool) (s : S)

private def score (src : Rect) (d : Heading) (w : I × Rect) :=
  [d.beamGap src w.2,src.focusDistance w.2]

private def selectBeam (frames : List (I × Rect)) (src : Rect) (d : Heading) :=
  (frames.filter fun w => d.inBeam src w.2).minOn? (score src d)

/-- Choose the smallest forward edge gap among eligible widgets, then the
nearest center. Equal scores follow declaration order. Use content frames
before clipping, with no wrap or fallback to a different row. -/
def beamTarget (src : Rect) (d : Heading) :=
  selectBeam (p.focusFrames scope s) src d

/-- A target exists exactly when a live widget lies in the beam.
Minimize center distance only among widgets tied for the smallest gap. -/
theorem beamTarget_spec (src : Rect) (d : Heading) :
    match p.beamTarget scope s src d with
    | none => ∀ w ∈ p.focusFrames scope s, d.inBeam src w.2 = false
    | some w => w ∈ p.focusFrames scope s ∧ d.inBeam src w.2 ∧
      ∀ v ∈ p.focusFrames scope s, d.inBeam src v.2 →
        d.beamGap src w.2 ≤ d.beamGap src v.2 ∧
        (d.beamGap src w.2 = d.beamGap src v.2 → src.focusDistance w.2 ≤ src.focusDistance v.2) := by
  unfold beamTarget selectBeam
  have spec := minOn?_filter_spec (score src d) (fun w => d.inBeam src w.2) (p.focusFrames scope s)
  cases hit : ((p.focusFrames scope s).filter fun w => d.inBeam src w.2).minOn? (score src d) with
  | none => rw [hit] at spec; exact spec
  | some w =>
    rw [hit] at spec
    refine ⟨spec.1,spec.2.1,fun v mv ok => ?_⟩
    have best := spec.2.2 v mv ok
    simp only [score,List.cons_le_cons_iff] at best
    omega

/-- The first eligible frame with the winning gap and distance wins the tie. -/
theorem beamTarget_first {src : Rect} {d : Heading} {w : I × Rect}
    (hit : p.beamTarget scope s src d = some w) :
    (p.focusFrames scope s).find? (fun v =>
      d.inBeam src v.2 && d.beamGap src v.2 == d.beamGap src w.2 &&
      src.focusDistance v.2 == src.focusDistance w.2) = some w := by
  unfold beamTarget selectBeam at hit
  simpa [score, Bool.and_assoc, Bool.beq_eq_decide_eq] using minOn?_first hit

/-- Build movement edges for the current screen. Keys without a destination
produce no edge, so normal activation handling still applies. -/
def beamMoves (bindings : List (K × Heading)) : Transitions I K :=
  p.directionalMoves scope s selectBeam bindings

theorem mem_beamMoves (bindings : List (K × Heading)) (e : Edge I K) :
    e ∈ p.beamMoves scope s bindings ↔
      ∃ d src dst, (e.action,d) ∈ bindings ∧ (e.source,src) ∈ p.focusFrames scope s ∧
        p.beamTarget scope s src d = some (e.target,dst) := by
  exact p.mem_directionalMoves scope s selectBeam bindings e

/-- Recompute geometric moves and the modal scope together on each screen. -/
def beamPlan (bindings : List (K × Heading)) (activate : S → I → K → Option A)
    (restore : S → I → A → S → I := fun _ i _ _ => i) : FocusPlan I S K A :=
  p.directionalPlan scope selectBeam bindings activate restore

/-- Every generated move stays in scope and advances along its bound heading. -/
theorem beamMoves_step [DecidableEq I] [DecidableEq K]
    (bindings : List (K × Heading)) {i j : I} {key : K}
    (hit : (p.beamMoves scope s bindings).step i key = some j) :
    ∃ d src dst, (key,d) ∈ bindings ∧ (i,src) ∈ p.focusFrames scope s ∧
      (j,dst) ∈ p.focusFrames scope s ∧ d.projection src < d.projection dst := by
  unfold Transitions.step at hit
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have keys := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq] at keys
  obtain ⟨rfl,rfl⟩ := keys
  obtain ⟨d,src,dst,bound,mem,target⟩ :=
    (p.mem_beamMoves scope s bindings e).mp (List.mem_of_find?_eq_some found)
  have spec := p.beamTarget_spec scope s src d
  rw [target] at spec
  exact ⟨d,src,dst,bound,mem,spec.1,Heading.inBeam_strict spec.2.1⟩

variable [DecidableEq I] [DecidableEq K] {E : Type} (game : System S A E)
  (bindings : List (K × Heading)) (activate : S → I → K → Option A)
  (restore : S → I → A → S → I)

/-- A bound geometric target takes priority over activation, leaves the game
state unchanged and emits no signals. -/
theorem beamPlan_step (ids : (p.widgets.map Widget.id).Nodup)
    (keys : (bindings.map Prod.fst).Nodup)
    {i j : I} {src dst : Rect} {k : K} {d : Heading}
    (live : (i,src) ∈ p.focusFrames scope s) (bound : (k,d) ∈ bindings)
    (hit : p.beamTarget scope s src d = some (j,dst)) :
    p.focusStep game (p.beamPlan scope bindings activate restore) (s,i) k =
      .ok ⟨(s,j),[]⟩ := by
  have spec := p.beamTarget_spec scope s src d
  rw [hit] at spec
  exact p.directionalPlan_step scope s selectBeam game bindings activate restore ids keys live bound hit spec.1

end Gamelib.Panel
