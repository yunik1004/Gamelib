import GamelibProofs.ContactTime
import GamelibProofs.RealMotion
import GamelibProofs.TwoBone
import Gamelib.Physics.OrbitContact

/-! Certify the first real contact, including a touch at a single irrational time. -/

namespace Gamelib.Motion.OrbitContact
open Gamelib.RealGeometry Gamelib.Animation.TwoBone
noncomputable section
variable (o : OrbitContact)

/-- The moving sphere center in orbit coordinates. -/
def center (t : ℝ) : Point :=
  let u := o.slope * t^(o.power+1)
  (o.arm * (1-u^2)/(1+u^2),2*o.arm*u/(1+u^2),0)

def contact : RealContact where
  left := o.center
  right _ := point o.target
  distance := o.distance
  nonneg := by exact_mod_cast o.nonneg
  left_cont := by unfold center; fun_prop (disch := intros; positivity)
  right_cont := continuous_const

private theorem gap_pos (t : ℝ) :
    0 < o.gap.valueReal (t^(o.power+1)) ↔
      (o.distance : ℝ)^2 < lengthSq (o.center t - point o.target) := by
  let d := 1 + ((o.slope : ℝ)*t^(o.power+1))^2
  have hd : 0 < d := by unfold d; positivity
  have eq : o.gap.valueReal (t^(o.power+1)) =
      (lengthSq (o.center t - point o.target) - (o.distance : ℝ)^2)*d := by
    simp [gap,Quadratic.valueReal,Vector3.normSq,center,lengthSq,dotReal,point,d]
    field_simp
    ring
  rw [eq,mul_pos_iff_of_pos_right hd,sub_pos]

theorem clearThrough_real {b : ℚ} (pos : 0 ≤ b) (bound : b ≤ 1) :
    o.clearThrough b ↔ ∀ t : ℝ, 0 ≤ t → t ≤ b → t ∉ o.contact.times := by
  rw [clearThrough,Option.isNone_iff_eq_none,Quadratic.contactWindow_none_real,Rat.cast_pow]
  have hb : (b : ℝ) ≤ 1 := by exact_mod_cast bound
  have eq (t : ℝ) (l : 0 ≤ t) (u : t ≤ b) :
      t ∉ o.contact.times ↔ 0 < o.gap.valueReal (t^(o.power+1)) := by
    rw [gap_pos]
    simp [RealContact.times,contact,l,u.trans hb]
  constructor
  · intro h t l u
    exact (eq t l u).mpr (h _ (pow_nonneg l _) (pow_le_pow_left₀ l u _))
  · intro h s l u
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc (f := fun r : ℝ => r^(o.power+1))
      (Rat.cast_nonneg.mpr pos) (by fun_prop) (show s ∈ Set.Icc _ _ from
        ⟨by simpa using l,u⟩)
    rw [← e]
    exact (eq t ht.1 ht.2).mp (h t ht.1 ht.2)

theorem first?_none (bits : ℕ) :
    o.first? bits = none ↔ o.contact.first? = none := by
  have h : o.contact.first? = none ↔ o.clearThrough 1 := by
    rw [clearThrough_real _ (by decide +kernel) (by decide +kernel)]
    rw [RealContact.first?_none]
    simp only [Set.mem_Icc,RealContact.times,Set.mem_inter_iff,Set.mem_ofPred_eq,Rat.cast_one]
    grind
  rw [h]
  unfold first?
  split_ifs <;> grind

private theorem refine_real {t : ℝ} (least : IsLeast o.contact.times t)
    (bits : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (l : (a : ℝ) ≤ t) (u : t ≤ b) :
    let p := o.refine a b bits
    (p.1 : ℝ) ≤ t ∧ t ≤ p.2 := by
  induction bits generalizing a b with
  | zero => exact ⟨l,u⟩
  | succ n ih =>
    have hab := Rat.cast_le.mp (l.trans u)
    have hall := o.clearThrough_real (b := (a+b)/2) (by linarith) (by linarith)
    rw [refine]
    split
    · rename_i h
      exact ih (by linarith) hb (le_of_not_gt fun lt =>
        (hall.mp h) t least.1.1.1 lt.le least.1) u
    · rename_i h
      rw [hall] at h
      push Not at h
      obtain ⟨r,_,hr,mem⟩ := h
      exact ih ha (by linarith) l ((least.2 mem).trans hr)

/-- The first real contact lies in the computed closed bracket. -/
theorem first?_real {bits : ℕ} {p : ℚ × ℚ} (ok : o.first? bits = some p) :
    ∃ t : ℝ, o.contact.first? = some t ∧ (p.1 : ℝ) ≤ t ∧ t ≤ p.2 := by
  obtain ⟨t,hit⟩ := Option.ne_none_iff_exists'.mp (show o.contact.first? ≠ none from
    fun e => by have := (o.first?_none bits).mpr e; simp [ok] at this)
  have least := (o.contact.first?_spec t).mp hit
  refine ⟨t,hit,?_⟩
  unfold first? at ok
  split at ok
  · contradiction
  split at ok
  · cases ok
    exact o.refine_real least bits (by decide +kernel) (by decide +kernel)
      (by simpa using least.1.1.1) (by simpa using least.1.1.2)
  · rename_i h
    cases ok
    rw [clearThrough_real _ (by decide +kernel) (by decide +kernel)] at h
    push Not at h
    obtain ⟨r,_,hr,mem⟩ := h
    exact ⟨by simpa using least.1.1.1,(least.2 mem).trans hr⟩

end
end Gamelib.Motion.OrbitContact
