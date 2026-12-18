import GamelibProofs.RealGeometry
import Gamelib.Physics.BallisticLanding

/-! Interpret descending platform crossings and compare their times over the reals. -/

namespace Gamelib.Motion
namespace LandingTime

/-- The exact time represented by the rational base and nonnegative radicand. -/
noncomputable def real (t : LandingTime) : ℝ := t.base + Real.sqrt t.square

private theorem below (a b : ℝ) (hb : 0 ≤ b) :
    a < 0 ∨ a*a < b*b ↔ a < b := by
  by_cases ha : a < 0
  · exact iff_of_true (.inl ha) (ha.trans_le hb)
  rw [or_iff_right ha,← sq,← sq,sq_lt_sq₀ (le_of_not_gt ha) hb]

private theorem above (a b : ℝ) (hb : 0 ≤ b) :
    a < 0 ∧ b*b < a*a ↔ b < -a := by
  by_cases ha : a < 0
  · rw [and_iff_right ha,← sq,← sq,← neg_sq a,sq_lt_sq₀ hb (by linarith)]
  exact iff_of_false (fun h => ha h.1) (by linarith)

theorem negative_real (t : LandingTime) (x v : ℚ) :
    t.negative x v = true ↔ (x : ℝ) + v*t.real < 0 := by
  have hr : 0 ≤ (t.square : ℝ) := Rat.cast_nonneg.mpr t.nonneg
  have hs := Real.sqrt_nonneg (t.square : ℝ)
  have he : ((v : ℝ)*Real.sqrt t.square)*((v : ℝ)*Real.sqrt t.square) =
      v*(v : ℝ)*t.square := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt hr]
  unfold negative real
  dsimp only
  split
  · rename_i hv
    have hn : (v : ℝ) < 0 := by exact_mod_cast hv
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    rw [← Rat.cast_lt (K := ℝ),← Rat.cast_lt (K := ℝ)]
    push_cast
    rw [← he,← neg_mul_neg ((v : ℝ)*Real.sqrt t.square),below _ _ (by nlinarith)]
    constructor <;> intro <;> linarith
  · rename_i hv
    have hn : 0 ≤ (v : ℝ) := Rat.cast_nonneg.mpr (le_of_not_gt hv)
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rw [← Rat.cast_lt (K := ℝ),← Rat.cast_lt (K := ℝ)]
    push_cast
    rw [← he,above _ _ (mul_nonneg hn hs)]
    constructor <;> intro <;> linarith

theorem before_real (t u : LandingTime) : t.before u = true ↔ t.real < u.real := by
  simp only [before,Bool.or_eq_true,negative_real,real]
  push_cast
  let d : ℝ := (t.base : ℝ) - u.base
  have h := below (d+Real.sqrt t.square) (Real.sqrt u.square) (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt (Rat.cast_nonneg.mpr u.nonneg)] at h
  have e := Real.sq_sqrt ((Rat.cast_nonneg.mpr t.nonneg : 0 ≤ (t.square : ℝ)))
  dsimp [d] at h
  constructor
  · intro hlt
    have : (t.base : ℝ) - u.base + Real.sqrt t.square < Real.sqrt u.square :=
      h.mp (by rcases hlt with hlt|hlt
               · left; linarith
               · right; nlinarith)
    linarith
  · intro hlt
    rcases h.mpr (by linarith) with neg | sq
    · left; linarith
    · right; nlinarith

end LandingTime

private theorem guarded (P : Prop) [Decidable P] (k : Unit → Option LandingTime) (t : LandingTime) :
    (guard P : Option Unit).bind k = some t ↔ P ∧ k () = some t := by
  by_cases h : P <;> simp [guard,h]

theorem Flight.crossing?_real {f : Flight} {p : MovingTop} {t : LandingTime}
    (hit : f.crossing? p = some t) :
    (f.y : ℝ) + f.vy*t.real - f.gravity*t.real^2/2 = p.y + p.vy*t.real ∧
    (f.vy : ℝ) - f.gravity*t.real < p.vy := by
  simp [Flight.crossing?,guarded] at hit
  obtain ⟨⟨⟨g,_⟩,_⟩,hit⟩ := hit
  obtain ⟨positive,_,_,_,eq⟩ := hit
  have hg : 0 < (f.gravity : ℝ) := by exact_mod_cast g
  have base : (t.base : ℝ) = ((f.vy : ℝ) - p.vy)/f.gravity := by
    rw [← eq]; simp
  have rad : (t.square : ℝ) = t.base*(t.base : ℝ) + 2*((f.y : ℝ) - p.y)/f.gravity := by
    rw [← eq]; simp
  have pos : 0 < (t.square : ℝ) := by
    rw [← eq]; exact_mod_cast positive
  have hs := Real.sq_sqrt pos.le
  have hr := Real.sqrt_pos.mpr pos
  have hd := (eq_div_iff hg.ne').mp base
  have hs' := (eq_div_iff hg.ne').mp (show (t.square : ℝ) - t.base*(t.base : ℝ) =
    2*((f.y : ℝ) - p.y)/f.gravity by linarith)
  unfold LandingTime.real
  constructor
  · linarith only [congrArg (fun z : ℝ => z*((t.base : ℝ)+Real.sqrt t.square)) hd,
      hs',congrArg (fun z : ℝ => z*f.gravity) hs]
  · nlinarith [mul_pos hg hr]

/-- A returned time lies in the closed segment after launch. The foot
descends in world coordinates and the open horizontal intervals overlap. -/
theorem Flight.crossing?_conditions {f : Flight} {p : MovingTop} {t : LandingTime}
    (hit : f.crossing? p = some t) :
    0 < t.real ∧ (p.start : ℝ) ≤ t.real ∧ t.real ≤ p.stop ∧
    (f.vy : ℝ) - f.gravity*t.real < 0 ∧
    |((f.x : ℝ) + f.vx*t.real) - (p.x + p.vx*t.real)| < f.halfWidth + (p.halfWidth : ℝ) := by
  simp [Flight.crossing?,guarded] at hit
  obtain ⟨_,_,⟨⟨pos,start⟩,stop⟩,down,⟨left,right⟩,eq⟩ := hit
  subst t
  rw [← Bool.not_eq_true] at start stop
  simp only [LandingTime.negative_real] at pos start stop down left right
  push_cast at pos start stop down left right
  rw [abs_lt]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Every accepted platform crossing bounds the selected time from above. -/
theorem Flight.first?_earliest {K : Type} (f : Flight) (tops : List (K × MovingTop))
    {k : K} {p : MovingTop} {t : LandingTime} (mem : (k,p) ∈ tops)
    (hit : f.crossing? p = some t) :
    ∃ key u, f.first? tops = some (key,u) ∧ u.real ≤ t.real := by
  induction tops using List.reverseRecOn with
  | nil => simp at mem
  | append_singleton tops kp ih =>
    obtain ⟨j,q⟩ := kp
    simp only [List.mem_append,List.mem_singleton] at mem
    unfold first?
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    generalize hb : List.foldl _ _ tops = result
    change f.first? tops = result at hb
    dsimp only
    rcases mem with prev | eq
    · obtain ⟨l,r,best,le⟩ := ih prev
      rw [← hb,best]
      cases f.crossing? q with
      | none => exact ⟨l,r,rfl,le⟩
      | some v =>
        by_cases hv : v.before r = true
        · exact ⟨j,v,by simp [hv],(LandingTime.before_real _ _ |>.mp hv).le.trans le⟩
        · exact ⟨l,r,by simp [hv],le⟩
    · cases eq
      rw [← hb,hit]
      cases f.first? tops with
      | none => exact ⟨k,t,rfl,le_rfl⟩
      | some z =>
        obtain ⟨l,r⟩ := z
        by_cases hv : t.before r = true
        · exact ⟨k,t,by simp [hv],le_rfl⟩
        · exact ⟨l,r,by simp [hv],le_of_not_gt (fun h => hv ((LandingTime.before_real _ _).mpr h))⟩

end Gamelib.Motion
