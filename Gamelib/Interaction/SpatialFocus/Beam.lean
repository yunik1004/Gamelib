import Gamelib.Interaction.SpatialFocus.Basic

/-! Check directional focus using the projected edges of each widget. -/

namespace Gamelib.Analog.Heading

/-- Half the projected span in the same doubled units as `projection`. -/
def radius (d : Heading) (r : Rect) : Nat :=
  match d with
  | .east | .west => r.width
  | .north | .south => r.height
  | _ => r.width + r.height

/-- Both widgets must have positive area. Forward edges may touch, but the
projections perpendicular to the heading must overlap by a positive length. -/
def inBeam (d : Heading) (src dst : Rect) : Bool :=
  let side := d.clockwise90
  decide (0 < src.width ∧ 0 < src.height ∧ 0 < dst.width ∧ 0 < dst.height ∧
    d.projection src + d.radius src ≤ d.projection dst - d.radius dst ∧
    (side.projection dst - side.projection src).natAbs < side.radius src + side.radius dst)

/-- Doubled forward gap from the source's far edge to the destination's
near edge. Return zero for touching edges and negative gaps. -/
def beamGap (d : Heading) (src dst : Rect) : Nat :=
  (d.projection dst - d.radius dst - (d.projection src + d.radius src)).toNat

theorem inBeam_strict {d : Heading} {src dst : Rect} (h : d.inBeam src dst) :
    d.projection src < d.projection dst := by
  simp only [inBeam,decide_eq_true_eq] at h
  have pos : 0 < d.radius src := by cases d <;> simp [radius] <;> omega
  omega

@[simp] theorem inBeam_self (d : Heading) (r : Rect) : d.inBeam r r = false := by
  exact Bool.eq_false_iff.mpr fun h => Int.lt_irrefl _ (inBeam_strict h)

/-- With one fixed heading, each later frame lies farther along the heading
than every earlier frame, even when only adjacent steps pass the beam test. -/
theorem inBeam_pairwise (d : Heading) (frames : List Rect)
    (steps : (frames.zip frames.tail).all fun (a,b) => d.inBeam a b) :
    frames.Pairwise (fun a b => d.projection a < d.projection b) := by
  induction frames with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      simp only [List.tail_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at steps
      have ab := inBeam_strict steps.1
      have later := ih steps.2
      refine List.pairwise_cons.mpr ⟨?_,later⟩
      intro c mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ab
      exact Int.lt_trans ab ((List.pairwise_cons.mp later).1 _ mem)

/-- Repeated beam moves along a fixed heading cannot revisit a frame. -/
theorem inBeam_nodup (d : Heading) (frames : List Rect)
    (steps : (frames.zip frames.tail).all fun (a,b) => d.inBeam a b) :
    frames.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  exact (d.inBeam_pairwise frames steps).imp fun lt eq => Int.ne_of_lt lt (congrArg d.projection eq)

theorem opposite_radius (d : Heading) (r : Rect) :
    d.opposite.radius r = d.radius r := by
  cases d <;> rfl

theorem inBeam_opposite (d : Heading) (src dst : Rect) :
    d.opposite.inBeam dst src = d.inBeam src dst := by
  simp only [inBeam,show d.opposite.clockwise90 = d.clockwise90.opposite from rfl,
    opposite_radius,opposite_projection,decide_eq_decide]
  omega

theorem beamGap_opposite (d : Heading) (src dst : Rect) :
    d.opposite.beamGap dst src = d.beamGap src dst := by
  simp only [beamGap,opposite_radius,opposite_projection]
  omega

end Gamelib.Analog.Heading
