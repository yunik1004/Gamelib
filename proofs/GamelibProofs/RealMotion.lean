module

public import GamelibProofs.RealGeometry

/-! First contact and constrained inverse kinematics on compact real domains.
The selectors use classical choice. They specify exact solutions for proofs. -/

open Gamelib.RealGeometry Set
noncomputable section
open scoped Classical

private theorem sq_cont {X : Type} [TopologicalSpace X] {f : X → Point}
    (hf : Continuous f) : Continuous fun x => lengthSq (f x) :=
  ((hf.fst.mul hf.fst).add (hf.snd.fst.mul hf.snd.fst)).add (hf.snd.snd.mul hf.snd.snd)

namespace Gamelib.Motion

/-- Continuous world-space center trajectories over a normalized frame.
Supply the sum of the two sphere radii as the contact distance. -/
public structure RealContact where
  left : ℝ → Point
  right : ℝ → Point
  distance : ℝ
  nonneg : 0 ≤ distance
  left_cont : Continuous left
  right_cont : Continuous right

namespace RealContact
variable (c : RealContact)

/-- Inclusive contact, including tangency and initial overlap. -/
@[expose] public def times : Set ℝ :=
  Icc 0 1 ∩ {t | lengthSq (c.left t - c.right t) ≤ c.distance ^ 2}

public theorem compact : IsCompact c.times :=
  isCompact_Icc.inter_right (isClosed_le (sq_cont (c.left_cont.sub c.right_cont)) continuous_const)

/-- Earliest contact in the frame, if any. -/
public def first? : Option ℝ :=
  if h : c.times.Nonempty then some (c.compact.exists_isLeast h).choose else none

public theorem first?_spec (t : ℝ) : c.first? = some t ↔ IsLeast c.times t := by
  unfold first?
  split
  next h =>
    have least := (c.compact.exists_isLeast h).choose_spec
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ least, fun ht => least.unique ht⟩
  next h => exact ⟨fun x => by contradiction,fun x => (h ⟨t,x.1⟩).elim⟩

public theorem first?_none : c.first? = none ↔
    ∀ t ∈ Icc (0 : ℝ) 1, c.distance ^ 2 < lengthSq (c.left t - c.right t) := by
  have clear : c.first? = none ↔ ¬ c.times.Nonempty := by simp [first?]
  rw [clear]
  simp [Set.Nonempty, times]

end RealContact
end Gamelib.Motion

namespace Gamelib.Animation

/-- A pose assigns each link its world-space displacement from the previous
joint. Bounds apply to each coordinate. Use the closed set for additional
constraints such as a minimum dot product between adjacent links. -/
public structure RealChain (n : ℕ) where
  root : Point
  lengthsSq : Fin n → ℝ
  lower : Fin n → Point
  upper : Fin n → Point
  allowed : Set (Fin n → Point) := Set.univ
  closed : IsClosed allowed := by exact isClosed_univ

namespace RealChain
variable {n : ℕ} (c : RealChain n)

/-- World-space end effector. -/
@[expose] public def tip (pose : Fin n → Point) := c.root + ∑ i, pose i

/-- All link constraints and the requested squared tip error. -/
@[expose] public def solutions (target : Point) (toleranceSq : ℝ) : Set (Fin n → Point) :=
  ((Icc c.lower c.upper ∩ c.allowed) ∩
    ⋂ i, {p | lengthSq (p i) = c.lengthsSq i}) ∩
    {p | lengthSq (c.tip p - target) ≤ toleranceSq}

variable (target : Point) (toleranceSq : ℝ)

private theorem tip_cont : Continuous c.tip :=
  continuous_const.add (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)

public theorem compact : IsCompact (c.solutions target toleranceSq) :=
  ((isCompact_Icc.inter_right c.closed).inter_right
    (isClosed_iInter fun i => isClosed_eq (sq_cont (continuous_apply i)) continuous_const)).inter_right
      (isClosed_le (sq_cont (c.tip_cont.sub continuous_const)) continuous_const)

/-- Select a globally minimum-error feasible pose. Ties are unspecified. -/
public def solve? : Option (Fin n → Point) :=
  if h : (c.solutions target toleranceSq).Nonempty then
    some ((c.compact target toleranceSq).exists_isMinOn h
      (sq_cont (c.tip_cont.sub (continuous_const (y := target)))).continuousOn).choose
  else none

public theorem solve?_spec {p : Fin n → Point} (ok : c.solve? target toleranceSq = some p) :
    p ∈ c.solutions target toleranceSq ∧
    ∀ q ∈ c.solutions target toleranceSq,
      lengthSq (c.tip p - target) ≤ lengthSq (c.tip q - target) := by
  unfold solve? at ok
  split at ok
  next h =>
    cases Option.some.inj ok
    have best := ((c.compact target toleranceSq).exists_isMinOn h
      (sq_cont (c.tip_cont.sub (continuous_const (y := target)))).continuousOn).choose_spec
    exact ⟨best.1,fun _ hq => best.2 hq⟩
  next => contradiction

public theorem solve?_none :
    c.solve? target toleranceSq = none ↔ ¬ (c.solutions target toleranceSq).Nonempty := by
  simp [solve?]

end RealChain
end Gamelib.Animation
end
