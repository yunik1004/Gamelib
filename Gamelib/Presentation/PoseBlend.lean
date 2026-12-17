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

private def dot (a b : Vector3) := a.x*b.x + a.y*b.y + a.z*b.z

private def root? (x : Rat) : Option Rat :=
  let r := (Nat.sqrt x.num.natAbs : Rat) / Nat.sqrt x.den
  if r*r = x then some r else none

-- The intersection circle has its center on the root-to-target axis.
-- Project the pole onto the perpendicular plane to choose a bend direction.
private def bend? (a b : Rat) (axis pole : Vector3) : Option Vector3 := do
  if axis.normSq = 0 then
    if a ≠ b then none
    else if a = 0 then some ⟨0,0,0⟩
    else if pole.normSq = 0 then none
    else return scale pole (← root? (a / pole.normSq))
  else
    let center := scale axis ((a - b + axis.normSq) / (2 * axis.normSq))
    let radiusSq := a - center.normSq
    if radiusSq = 0 then some center
    else
      let dir := pole - scale axis (dot pole axis / axis.normSq)
      if dir.normSq = 0 then none
      else return center + scale dir (← root? (radiusSq / dir.normSq))

/-- Exact positional inverse kinematics. Bend toward the world-space pole.
Return none for an unreachable target, an ambiguous bend direction or a
required square root outside the rationals. Straight limbs need no pole offset. -/
def solve? (chain : TwoBone) (target pole : Vector3) : Option TwoBone := do
  let a := (chain.joint - chain.root).normSq
  let b := (chain.tip - chain.joint).normSq
  let joint := chain.root + (← bend? a b (target - chain.root) (pole - chain.root))
  guard ((joint - chain.root).normSq = a ∧ (target - joint).normSq = b)
  return ⟨chain.root,joint,target⟩

/-- Every result pins the root, reaches the target and preserves both link lengths. -/
theorem solve?_spec (chain : TwoBone) (target pole : Vector3) {out : TwoBone}
    (hit : chain.solve? target pole = some out) :
    out.root = chain.root ∧ out.tip = target ∧
      (out.joint - out.root).normSq = (chain.joint - chain.root).normSq ∧
      (out.tip - out.joint).normSq = (chain.tip - chain.joint).normSq := by
  simp [solve?,guard,Option.bind_eq_some_iff] at hit
  grind

end TwoBone
end Gamelib.Animation
