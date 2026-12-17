import Gamelib.Core.Tuning
import Gamelib.Time.RateTarget.Basic

/-! Clamp a resource to its limits and find the first threshold crossing at a fixed rate. -/

namespace Gamelib.Tuning

/-- A reading within the limits of one tuning row. -/
abbrev Level (p : Tuning) := { v : Rat // p.minimum ≤ v ∧ v ≤ p.maximum }

def initialLevel (p : Tuning) (h : p.valid) : p.Level :=
  ⟨p.initial,by simpa [valid] using h⟩

/-- Inclusive thresholds on a bounded resource. -/
inductive Threshold where
  | atLeast (target : Rat)
  | atMost (target : Rat)
  deriving Repr, DecidableEq

def Threshold.met : Threshold → Rat → Prop
  | .atLeast x, v => x ≤ v
  | .atMost x, v => v ≤ x

instance (q : Threshold) (v : Rat) : Decidable (q.met v) := by
  cases q <;> unfold Threshold.met <;> infer_instance

namespace Level

variable {p : Tuning}

/-- Apply a constant signed rate. Discard excess at either limit. -/
def advance (s : p.Level) (rate : Rat) (duration : Nat) : p.Level :=
  ⟨max p.minimum (min p.maximum (s.val + duration * rate)),by
    have := s.property
    simp only [Rat.max_def,Rat.min_def]
    grind⟩

@[simp] theorem advance_zero (s : p.Level) (rate : Rat) : s.advance rate 0 = s := by
  apply Subtype.ext
  have := s.property
  simp [advance,Rat.max_def,Rat.min_def,Rat.add_zero]
  grind

private theorem clamp_twice (s : p.Level) (a b : Rat)
    (sign : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) :
    max p.minimum (min p.maximum (s.val + (a+b))) =
      max p.minimum (min p.maximum (max p.minimum (min p.maximum (s.val+a)) + b)) := by
  have := s.property
  simp only [Rat.min_def,Rat.max_def]
  grind

theorem advance_add (s : p.Level) (rate : Rat) (a b : Nat) :
    s.advance rate (a+b) = (s.advance rate a).advance rate b := by
  apply Subtype.ext
  simp only [advance,Rat.natCast_add,Rat.add_mul]
  apply clamp_twice
  rcases (Rat.le_total : 0 ≤ rate ∨ rate ≤ 0) with up | down
  · exact Or.inl ⟨Rat.mul_nonneg Rat.natCast_nonneg up,Rat.mul_nonneg Rat.natCast_nonneg up⟩
  have neg (d : Nat) : d * rate ≤ 0 := by
    simpa using Rat.mul_le_mul_of_nonneg_left down (Rat.natCast_nonneg (a := d))
  exact Or.inr ⟨neg a,neg b⟩

/-- Elapsed ticks until the inclusive threshold holds. Return zero if it already
holds and none if no finite delay can reach it. -/
def waitFor (x : p.Level) (r : Rat) : Threshold → Option Nat
  | .atLeast v =>
    if v ≤ p.minimum then some 0
    else if p.maximum < v then none
    else Capacity.delay? r (v-x.val)
  | .atMost v =>
    if p.maximum ≤ v then some 0
    else if v < p.minimum then none
    else Capacity.delay? (-r) (x.val-v)

theorem waitFor_spec (x : p.Level) (r : Rat) (q : Threshold) :
    Capacity.FirstAt (fun d => q.met (x.advance r d).val) (x.waitFor r q) := by
  cases q with
  | atLeast v =>
    rw [waitFor]
    split
    · exact ⟨Rat.le_trans (by assumption) (x.advance r 0).property.1,by simp⟩
    split
    · intro d
      have := (x.advance r d).property
      simp only [Threshold.met]
      grind
    apply (Capacity.delay_first _ _).congr
    intro d
    simp only [advance,Threshold.met,Rat.max_def,Rat.min_def]
    grind
  | atMost v =>
    rw [waitFor]
    split
    · exact ⟨Rat.le_trans (x.advance r 0).property.2 (by assumption),by simp⟩
    split
    · intro d
      have := (x.advance r d).property
      simp only [Threshold.met]
      grind
    apply (Capacity.delay_first _ _).congr
    intro d
    simp only [advance,Threshold.met,Rat.max_def,Rat.min_def,Rat.mul_neg]
    grind

end Level
end Gamelib.Tuning
