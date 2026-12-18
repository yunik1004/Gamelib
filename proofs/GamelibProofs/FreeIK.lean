import Gamelib.Presentation.FreeIK
import GamelibProofs.InverseKinematics

/-! Verify a planar witness and bound the error of every metric-space competitor. -/

namespace Gamelib.Animation.FreeIK
noncomputable section

/-- A chain in any metric space. The joints may lie outside the plane
used by the solver. -/
def Reaches {X : Type} [MetricSpace X] (base tip : X) : List ℚ → Prop
  | [] => base = tip
  | a :: rest => ∃ q, dist base q = a ∧ Reaches q tip rest

private theorem reach_bounds {X : Type} [MetricSpace X] (base tip : X) (lengths : List ℚ)
    (h : Reaches base tip lengths) :
    ((shell lengths).inner : ℝ) ≤ dist base tip ∧ dist base tip ≤ (shell lengths).outer := by
  induction lengths generalizing base with
  | nil =>
    change base = tip at h
    simp [shell,h]
  | cons a rest ih =>
    obtain ⟨q,d,r⟩ := h
    obtain ⟨l,u⟩ := ih q r
    have x := dist_triangle base q tip
    have y := dist_triangle q base tip
    have z := dist_triangle base tip q
    rw [dist_comm q base] at y
    rw [dist_comm tip q] at z
    rw [shell,Shell.prepend]
    simp only [Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_add,max_le_iff]
    exact ⟨⟨dist_nonneg,by constructor <;> linarith⟩,by linarith⟩

/-- Compare the reported error with every chain of the same lengths,
including competitors in three-dimensional Euclidean space. -/
theorem solve?_optimal {ls : List ℚ} {t : ℚ} {p : Pose} (ok : solve? ls t = some p)
    {X : Type} [MetricSpace X] {base tip target : X} (ht : dist base target = t)
    (h : Reaches base tip ls) : (p.error : ℝ) ≤ dist tip target := by
  obtain ⟨l,u⟩ := reach_bounds base tip ls h
  have x := dist_triangle base tip target
  have y := dist_triangle base target tip
  rw [dist_comm target tip] at y
  simp [solve?,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rfl⟩ := ok
  simp only [Rat.cast_max,Rat.cast_min,Rat.cast_sub]
  simp only [max_def,min_def]
  split_ifs <;> linarith

private theorem localStep {a r d : ℚ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (l : r-a ≤ d) (m : a-r ≤ d) (u : d ≤ r+a) :
    let z := turn a r d
    0 ≤ (z.acrossSq : ℝ) ∧ (z.along : ℝ)^2 + z.acrossSq = (a : ℝ)^2 ∧
      ((r : ℝ)-z.along)^2 + z.acrossSq = (d : ℝ)^2 := by
  have x := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr m)
  have y := mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ r+a+d by linarith)
  by_cases zero : r = 0
  · have e : d = a := by linarith
    simp [turn,zero,e]
  have pr : 0 < 2*r := mul_pos (by norm_num) (lt_of_le_of_ne hr (Ne.symm zero))
  let v := (r*r + a*a - d*d)/(2*r)
  have low : -a ≤ v := (le_div_iff₀ pr).mpr (by nlinarith)
  have high : v ≤ a := (div_le_iff₀ pr).mpr (by nlinarith)
  have area : 0 ≤ a*a - v*v := by nlinarith
  have eq : (r-v)^2 + (a*a - v*v) = d^2 := by
    have e : v * (2*r) = r*r+a*a-d*d := div_mul_cancel₀ _ pr.ne'
    nlinarith
  simp only [turn,ite_eq_right zero]
  exact ⟨Rat.cast_nonneg.mpr area,by push_cast; ring,by exact_mod_cast eq⟩

/-- Displacement in world axes when the local forward vector is (x,y). -/
def Step.dx (z : Step) (x y : ℝ) := z.along*x - √(z.acrossSq : ℝ)*y
def Step.dy (z : Step) (x y : ℝ) := z.along*y + √(z.acrossSq : ℝ)*x

/-- The remaining vector to the tip is (u,v). Every step has a real
transverse component and moves by exactly the specified link length. -/
def Realizes (u v : ℝ) : List ℚ → List Step → Prop
  | [], [] => u = 0 ∧ v = 0
  | a :: ls, z :: zs =>
    0 ≤ z.acrossSq ∧ ∃ x y : ℝ, x^2+y^2 = 1 ∧
      z.dx x y ^ 2 + z.dy x y ^ 2 = (a : ℝ)^2 ∧
      Realizes (u - z.dx x y) (v - z.dy x y) ls zs
  | _,_ => False

private theorem axes (r u v : ℝ) (h : u^2 + v^2 = r^2) :
    ∃ x y : ℝ, x^2+y^2 = 1 ∧ u = r*x ∧ v = r*y := by
  by_cases zero : r = 0
  · subst r
    exact ⟨1,0,by norm_num,by nlinarith [sq_nonneg v],by nlinarith [sq_nonneg u]⟩
  exact ⟨u/r,v/r,by field_simp; nlinarith,by field_simp,by field_simp⟩

private theorem build_real (ls : List ℚ) (ok : ∀ a ∈ ls, 0 ≤ a)
    (r : ℚ) (l : (shell ls).inner ≤ r) (b : r ≤ (shell ls).outer)
    (u v : ℝ) (dist : u^2+v^2 = (r : ℝ)^2) : Realizes u v ls (build r ls) := by
  induction ls generalizing r u v with
  | nil =>
    have eq : r = 0 := le_antisymm b l
    rw [eq,Rat.cast_zero] at dist
    exact ⟨by nlinarith [sq_nonneg v],by nlinarith [sq_nonneg u]⟩
  | cons a rest ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨nonneg,valid⟩ := shell_valid rest ok.2
    obtain ⟨lo,hi,x1,x2,x3,pos⟩ := residual_spec ok.1 valid l b
    let d := residual (shell rest) a r
    let z := turn a r d
    obtain ⟨area,link,tail⟩ := localStep ok.1 pos (nonneg.trans lo) x1 x2 x3
    obtain ⟨x,y,axis,hx,hy⟩ := axes r u v dist
    have hsq : (√(z.acrossSq : ℝ))^2 = z.acrossSq := Real.sq_sqrt area
    refine ⟨Rat.cast_nonneg.mp area,x,y,axis,?_,ih ok.2 d lo hi _ _ ?_⟩
    · change z.dx x y ^ 2 + z.dy x y ^ 2 = _
      calc
        _ = ((z.along : ℝ)^2 + (√(z.acrossSq : ℝ))^2) * (x^2+y^2) := by
          unfold Step.dx Step.dy; ring
        _ = _ := by rw [hsq,axis,mul_one]; exact link
    · change (u-z.dx x y)^2 + (v-z.dy x y)^2 = _
      calc
        _ = (((r : ℝ) - z.along)^2 + (√(z.acrossSq : ℝ))^2) * (x^2+y^2) := by
          rw [hx,hy]; unfold Step.dx Step.dy; ring
        _ = _ := by rw [hsq,axis,mul_one]; exact tail

/-- A returned pose reaches the reported point on the target axis,
so its absolute distance to the target equals the reported error. -/
theorem solve?_real {ls : List ℚ} {t : ℚ} {p : Pose} (ok : solve? ls t = some p) :
    Realizes p.reach 0 ls p.steps ∧ |(p.reach : ℝ) - t| = p.error := by
  simp [solve?,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,valid⟩,rfl⟩ := ok
  have bounds := (shell_valid ls valid).2
  refine ⟨build_real ls valid _ (le_max_left _ _) (max_le bounds (min_le_right _ _)) _ _ (by simp),?_⟩
  simp [abs_eq_max_neg]

end
end Gamelib.Animation.FreeIK
