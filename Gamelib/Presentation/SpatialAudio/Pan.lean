import Gamelib.Space.Rigid

/-! Split linear gain across two channels along the listener’s local X axis. -/

namespace Gamelib

/-- Linear amplitude multipliers for the two output channels. -/
structure StereoGain where
  left : Rat
  right : Rat
  deriving DecidableEq, Repr

def StereoGain.total (g : StereoGain) := g.left + g.right

/-- Constant-sum panning along the listener's local X axis. At a lateral
distance of `width` or more, one channel carries the entire signal. -/
structure StereoPan where
  width : Rat
  positive : 0 < width := by decide +kernel
  deriving DecidableEq, Repr

namespace StereoPan
variable (pan : StereoPan)

/-- Fraction routed to the right channel at a signed lateral offset. -/
def rightShare (x : Rat) : Rat :=
  max 0 (min 1 ((pan.width+x)/(pan.width+pan.width)))

theorem share_bounds (x : Rat) : 0 ≤ pan.rightShare x ∧ pan.rightShare x ≤ 1 := by
  simp only [rightShare,Rat.max_def,Rat.min_def]
  grind

theorem right_iff (x : Rat) : pan.rightShare x = 1 ↔ pan.width ≤ x := by
  have pos : 0 < pan.width+pan.width := by have := pan.positive; grind
  have eq := Rat.div_lt_iff (a := pan.width+x) (c := 1) pos
  rw [Rat.one_mul] at eq
  simp only [rightShare,Rat.max_def,Rat.min_def]
  grind

theorem mirror (x : Rat) : pan.rightShare (-x) = 1 - pan.rightShare x := by
  let w := pan.width+pan.width
  have pos : 0 < w := by unfold w; have := pan.positive; grind
  have eq : (pan.width + -x)/w + (pan.width+x)/w = 1 := by
    rw [Rat.div_def,Rat.div_def,← Rat.add_mul,show pan.width + -x + (pan.width+x) = w by
      unfold w; grind,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)]
  unfold w at eq
  simp only [rightShare,Rat.max_def,Rat.min_def]
  grind

theorem left_iff (x : Rat) : pan.rightShare x = 0 ↔ x ≤ -pan.width := by
  have := pan.right_iff (-x)
  rw [mirror] at this
  grind

theorem monotone {x y : Rat} (le : x ≤ y) : pan.rightShare x ≤ pan.rightShare y := by
  have pos : 0 < pan.width+pan.width := by have := pan.positive; grind
  have := Rat.mul_le_mul_of_nonneg_right
    (show pan.width+x ≤ pan.width+y by grind) (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  simp only [rightShare,Rat.max_def,Rat.min_def,Rat.div_def]
  grind

/-- Split a mono gain after distance attenuation and barrier transmission. -/
def splitGain (x gain : Rat) : StereoGain :=
  let r := pan.rightShare x
  ⟨gain*(1-r),gain*r⟩

theorem split_total (x gain : Rat) : (pan.splitGain x gain).total = gain := by
  simp only [splitGain,StereoGain.total]
  grind

theorem split_nonneg (x gain : Rat) (lo : 0 ≤ gain) :
    0 ≤ (pan.splitGain x gain).left ∧ 0 ≤ (pan.splitGain x gain).right := by
  obtain ⟨l,h⟩ := pan.share_bounds x
  exact ⟨Rat.mul_nonneg lo (by grind),Rat.mul_nonneg lo l⟩

theorem split_mirror (x gain : Rat) :
    pan.splitGain (-x) gain = ⟨(pan.splitGain x gain).right,(pan.splitGain x gain).left⟩ := by
  simp only [splitGain,mirror,StereoGain.mk.injEq]
  grind

/-- The source is in world coordinates. The listening point is local to
the listener pose. Positive local X points right. -/
def atPoint (source : Vector3) (listener : Rigid3) (ear : Vector3) (gain : Rat) :=
  pan.splitGain ((listener.inverse.point source).x-ear.x) gain

theorem atPoint_rigid (move listener : Rigid3) (source ear : Vector3) (gain : Rat) :
    pan.atPoint (move.point source) (move.compose listener) ear gain =
      pan.atPoint source listener ear gain := by
  have eq : (move.compose listener).inverse.point (move.point source) =
      listener.inverse.point source := by
    have h := (move.compose listener).inverse_point (listener.inverse.point source)
    rw [Rigid3.compose_point,Rigid3.point_inverse] at h
    exact h
  rw [atPoint,eq,atPoint]

end StereoPan

end Gamelib
