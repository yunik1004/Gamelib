import GamelibProofs.TwoBone
import Gamelib.Presentation.BendBounds

/-! Interpret the three rational coordinate intervals of a symbolic bend over the reals. -/

namespace Gamelib.Animation.TwoBone.Bend
open Gamelib.RealGeometry

/-- Each axis of the real point lies in the closed rational box. -/
def Bounds.containsReal (box : Bounds) (p : Point) : Prop :=
  (box.x.first : ℝ) ≤ p.1 ∧ p.1 ≤ box.x.last ∧
  (box.y.first : ℝ) ≤ p.2.1 ∧ p.2.1 ≤ box.y.last ∧
  (box.z.first : ℝ) ≤ p.2.2 ∧ p.2.2 ≤ box.z.last

private theorem axis {c d : ℚ} {s t : Interval ℚ} {r : ℝ}
    (lo : (s.first : ℝ) ≤ r) (hi : r ≤ (s.last : ℝ))
    (a : t.contains (c + d*s.first)) (b : t.contains (c + d*s.last)) :
    (t.first : ℝ) ≤ (c : ℝ) + r*d ∧ (c : ℝ) + r*d ≤ (t.last : ℝ) := by
  have cast (v : ℚ) (h : t.contains (c + d*v)) :
      (t.first : ℝ) ≤ (c : ℝ) + v*(d : ℝ) ∧ (c : ℝ) + v*(d : ℝ) ≤ (t.last : ℝ) := by
    rw [mul_comm (v : ℝ)]
    exact_mod_cast And.intro h.1 h.2
  have x := cast _ a
  have y := cast _ b
  rcases le_total 0 (d : ℝ) with pos | neg
  · exact ⟨x.1.trans (add_le_add_right (mul_le_mul_of_nonneg_right lo pos) _),
      (add_le_add_right (mul_le_mul_of_nonneg_right hi pos) _).trans y.2⟩
  · exact ⟨y.1.trans (add_le_add_right (mul_le_mul_of_nonpos_right hi neg) _),
      (add_le_add_right (mul_le_mul_of_nonpos_right lo neg) _).trans x.2⟩

/-- The box encloses the exact joint, including irrational coordinates. -/
theorem bounds?_real {b : Bend} {precision : ℕ} {box : Bounds}
    (hit : b.bounds? precision = some box) : box.containsReal b.jointReal := by
  obtain ⟨lo,hi,_⟩ := Radical.sqrtBounds?_real (bounds?_root hit)
  have a := bounds?_contains hit (r := box.root.first) ⟨Rat.le_refl, box.root.ordered⟩
  have c := bounds?_contains hit (r := box.root.last) ⟨box.root.ordered, Rat.le_refl⟩
  have x := axis (c := b.center.x) (d := b.direction.x) (s := box.root) (t := box.x) lo hi a.1 c.1
  have y := axis (c := b.center.y) (d := b.direction.y) (s := box.root) (t := box.y) lo hi a.2.1 c.2.1
  have z := axis (c := b.center.z) (d := b.direction.z) (s := box.root) (t := box.z) lo hi a.2.2 c.2.2
  exact ⟨x.1,x.2,y.1,y.2,z⟩

private theorem polarize (a b : Vector3) :
    (a+b).normSq = a.normSq + b.normSq + 2 * dot a b := by
  simp only [Vector3.normSq,Vector3.add_eq,dot]
  ring

private theorem dot_rotate (r : Rotation3) (a b : Vector3) :
    dot (r.rotate a) (r.rotate b) = dot a b := by
  have h := r.rotate_norm (a+b)
  rw [r.rotate_add,polarize,polarize,r.rotate_norm,r.rotate_norm] at h
  linarith

/-- A rigid world transform preserves the squared length from an anchor to
the exact joint, even when the joint cannot be stored as a rational point. -/
theorem world_length (pose : Rigid3) {b : Bend} {p : Vector3} {sq : ℚ}
    (nonneg : 0 ≤ b.radicand) (h : b.matches p sq) :
    lengthSq ((b.world pose).jointReal - point (pose.point p)) = (sq : ℝ) := by
  apply matches_real (b := b.world pose) nonneg
  simp only [Bend.matches,world,Rigid3.point,Vector3.offset,← Rotation3.rotate_sub,
    Rotation3.rotate_norm,dot_rotate]
  exact h

end Gamelib.Animation.TwoBone.Bend
