import Gamelib.Core.Radical
import Gamelib.Space.Rigid

/-! Blend local bone transforms and solve two-link targets in world space. -/

namespace Gamelib.Animation

/-- Each leaf samples a pose from the caller's controls, such as a tick and
movement speed. Each branch supplies a separate right-hand weight per bone. -/
inductive BlendTree (B C : Type) where
  | leaf (pose : C → B → Rigid3)
  | mix (weight : C → B → Rat) (left right : BlendTree B C)

namespace BlendTree

variable {B C : Type}

/-- Clamp the weight to the unit interval. At either endpoint sample only
the selected branch. Inside, interpolate positions and sign-aligned rotations. -/
def sample (tree : BlendTree B C) (control : C) (bone : B) : Rigid3 :=
  match tree with
  | .leaf pose => pose control bone
  | .mix weight left right =>
    let w := weight control bone
    if w ≤ 0 then left.sample control bone
    else if 1 ≤ w then right.sample control bone
    else
      let a := left.sample control bone
      let b := right.sample control bone
      ⟨a.position.lerp b.position w,a.rotation.mix b.rotation w⟩

-- Keep pending branches on the heap for deeply nested blends. A branch
-- at either endpoint only adds the selected child to the work list.
private inductive Frame (B C : Type) where
  | visit (tree : BlendTree B C)
  | right (weight : Rat) (tree : BlendTree B C)
  | join (weight : Rat) (left : Rigid3)

private def ticks : BlendTree B C → Nat
  | .leaf _ => 1
  | .mix _ l r => ticks l + ticks r + 3

private def work : List (Frame B C) → Nat
  | [] => 0
  | .visit tree :: rest => ticks tree + work rest
  | .right _ tree :: rest => ticks tree + 2 + work rest
  | .join .. :: rest => 1 + work rest

private def run (c : C) (bone : B) : List (Frame B C) → Rigid3 → Rigid3
  | [], value => value
  | .visit (.leaf pose) :: rest, _ => run c bone rest (pose c bone)
  | .visit (.mix weight left right) :: rest, value =>
    let w := weight c bone
    if w ≤ 0 then run c bone (.visit left :: rest) value
    else if 1 ≤ w then run c bone (.visit right :: rest) value
    else run c bone (.visit left :: .right w right :: rest) value
  | .right w right :: rest, a =>
    run c bone (.visit right :: .join w a :: rest) a
  | .join w a :: rest, b =>
    run c bone rest ⟨a.position.lerp b.position w,a.rotation.mix b.rotation w⟩
termination_by stack _ => work stack
decreasing_by all_goals simp [work,ticks] <;> omega

private theorem run_visit (tree : BlendTree B C) (c : C) (bone : B)
    (rest : List (Frame B C)) (value : Rigid3) :
    run c bone (.visit tree :: rest) value = run c bone rest (tree.sample c bone) := by
  induction tree generalizing rest value with
  | leaf => rw [run,sample]
  | mix weight left right ihl ihr =>
    rw [run,sample]
    dsimp only
    split
    · exact ihl _ _
    split
    · exact ihr _ _
    rw [ihl,run,ihr,run]

private def sampleStack (tree : BlendTree B C) (c : C) (bone : B) :=
  run c bone [.visit tree] {}

@[csimp] private theorem sample_stack : @sample = @sampleStack := by
  funext B C tree c bone
  rw [sampleStack,run_visit,run]

variable (w : C → B → Rat) (a b : BlendTree B C) (c : C) (bone : B)

theorem sample_left (h : w c bone ≤ 0) :
    (mix w a b).sample c bone = a.sample c bone := by simp [sample,h]

theorem sample_right (h : 1 ≤ w c bone) :
    (mix w a b).sample c bone = b.sample c bone := by
  simp [sample,h,show ¬ w c bone ≤ 0 by grind]

/-- A common squared radius bound on the two offsets also holds after blending. -/
theorem sample_bound {bound : Rat}
    (ha : (a.sample c bone).position.normSq ≤ bound)
    (hb : (b.sample c bone).position.normSq ≤ bound) :
    ((mix w a b).sample c bone).position.normSq ≤ bound := by
  rw [sample]
  dsimp only
  split
  · exact ha
  split
  · exact hb
  exact Vector3.lerp_normSq_le _ _ (by grind) (by grind) ha hb

end BlendTree

/-- World positions of a two-link chain, such as shoulder, elbow and wrist. -/
structure TwoBone where
  root : Vector3
  joint : Vector3
  tip : Vector3
  deriving Repr, DecidableEq

namespace TwoBone

private def scale (v : Vector3) (t : Rat) : Vector3 := ⟨v.x*t,v.y*t,v.z*t⟩

def dot (a b : Vector3) := a.x*b.x + a.y*b.y + a.z*b.z

/-- Exact world-space joint position, center + direction times the principal
square root of radicand. Keep this form until a numeric sample is needed. -/
structure Bend where
  center : Vector3
  direction : Vector3
  radicand : Rat
  deriving Repr, DecidableEq

def Bend.atScale (b : Bend) (r : Rat) := b.center + scale b.direction r

/-- The constant term of the squared distance equals the requested value
and its square-root coefficient vanishes. -/
def Bend.matches (b : Bend) (p : Vector3) (sq : Rat) : Prop :=
  (b.center - p).normSq + b.radicand*b.direction.normSq = sq ∧
    dot (b.center - p) b.direction = 0

instance (b : Bend) (p : Vector3) (sq : Rat) : Decidable (b.matches p sq) := by
  unfold Bend.matches
  infer_instance

-- Intersect the two spheres and project the pole onto the bend plane.
private def candidate? (root : Vector3) (a b : Rat) (axis pole : Vector3) : Option Bend := do
  if axis.normSq = 0 then
    if a ≠ b then none
    else if a = 0 then some ⟨root,⟨0,0,0⟩,0⟩
    else if pole.normSq = 0 then none
    else some ⟨root,pole,a / pole.normSq⟩
  else
    let offset := scale axis ((a - b + axis.normSq) / (2 * axis.normSq))
    let radiusSq := a - offset.normSq
    if radiusSq = 0 then some ⟨root + offset,⟨0,0,0⟩,0⟩
    else
      let dir := pole - scale axis (dot pole axis / axis.normSq)
      if dir.normSq = 0 then none
      else some ⟨root + offset,dir,radiusSq / dir.normSq⟩

/-- Solve for a joint without rounding. Reject unreachable targets and
ambiguous bends. Straight limbs need no pole offset. -/
def solveRadical? (chain : TwoBone) (target pole : Vector3) : Option Bend := do
  let a := (chain.joint - chain.root).normSq
  let b := (chain.tip - chain.joint).normSq
  let joint ← candidate? chain.root a b (target - chain.root) (pole - chain.root)
  guard (0 ≤ joint.radicand ∧ joint.matches chain.root a ∧ joint.matches target b)
  return joint

theorem solveRadical?_spec {chain : TwoBone} {target pole : Vector3} {b : Bend}
    (h : chain.solveRadical? target pole = some b) :
    0 ≤ b.radicand ∧ b.matches chain.root (chain.joint - chain.root).normSq ∧
      b.matches target (chain.tip - chain.joint).normSq := by
  simp [solveRadical?,guard,Option.bind_eq_some_iff] at h
  grind

/-- Return an exact rational pose. Use solveRadical? to keep irrational joints. -/
def solve? (chain : TwoBone) (target pole : Vector3) : Option TwoBone := do
  let bend ← chain.solveRadical? target pole
  let joint := bend.atScale (← Radical.sqrtRat? bend.radicand)
  guard ((joint - chain.root).normSq = (chain.joint - chain.root).normSq ∧
    (target - joint).normSq = (chain.tip - chain.joint).normSq)
  return ⟨chain.root,joint,target⟩

/-- Every result pins the root, reaches the target and preserves both link lengths. -/
theorem solve?_spec (chain : TwoBone) (target pole : Vector3) {out : TwoBone}
    (hit : chain.solve? target pole = some out) :
    out.root = chain.root ∧ out.tip = target ∧
      (out.joint - out.root).normSq = (chain.joint - chain.root).normSq ∧
      (out.tip - out.joint).normSq = (chain.tip - chain.joint).normSq := by
  simp [solve?,guard,Option.bind_eq_some_iff] at hit
  grind

/-- Check both link lengths in squared world units. -/
def Within (expected actual tolerance : Rat) : Prop :=
  expected - tolerance ≤ actual ∧ actual ≤ expected + tolerance

instance (x y t : Rat) : Decidable (Within x y t) := by unfold Within; infer_instance

/-- Sample the middle of the root enclosure. The precision controls the
scalar root interval. The separate tolerance bounds the absolute error of
each squared link length. Return none for invalid inputs, missing bends or
excess error. Increase precision to tighten the enclosure. -/
def solveApprox? (chain : TwoBone) (target pole : Vector3) (precision : Nat)
    (tolerance : Rat) : Option TwoBone := do
  let bend ← chain.solveRadical? target pole
  let (lo,hi) ← Radical.sqrtBounds? bend.radicand precision
  let joint := bend.atScale ((lo+hi)/2)
  guard (0 ≤ tolerance ∧
    Within (chain.joint - chain.root).normSq (joint - chain.root).normSq tolerance ∧
    Within (chain.tip - chain.joint).normSq (target - joint).normSq tolerance)
  return ⟨chain.root,joint,target⟩

theorem solveApprox?_spec {chain out : TwoBone} {target pole : Vector3}
    {precision : Nat} {tolerance : Rat}
    (h : chain.solveApprox? target pole precision tolerance = some out) :
    out.root = chain.root ∧ out.tip = target ∧ 0 ≤ tolerance ∧
    Within (chain.joint - chain.root).normSq (out.joint - out.root).normSq tolerance ∧
    Within (chain.tip - chain.joint).normSq (out.tip - out.joint).normSq tolerance := by
  simp [solveApprox?,guard,Option.bind_eq_some_iff] at h
  grind

end TwoBone
end Gamelib.Animation
