import Gamelib.Presentation.Surface
import Gamelib.Space.Rigid
import Gamelib.Core.Foundation.Sum

/-! Deform a mesh vertex with world-space bone transforms and match surface
bindings across mesh parts. -/

namespace Gamelib.Skinning

variable {B : Type}

/-- Bone IDs can repeat. Each occurrence contributes its own nonnegative weight. -/
structure Vertex (B : Type) where
  rest : Vector3
  weights : List (B × Rat)
  deriving Repr, DecidableEq

/-- A vertex needs total influence one. The empty list fails this check. -/
def valid (v : Vertex B) : Bool :=
  v.weights.all (fun p => 0 ≤ p.2) && sumBy Prod.snd v.weights == 1

theorem valid_iff (v : Vertex B) :
    valid v ↔ (∀ p ∈ v.weights, 0 ≤ p.2) ∧ (v.weights.map Prod.snd).sum = 1 := by
  simp [valid]

private def weighted (base : Vector3) (delta : B → Vector3) :=
  fun (ws : List (B × Rat)) => ws.foldl (fun a p =>
    let d := delta p.1
    (⟨a.x+p.2*d.x,a.y+p.2*d.y,a.z+p.2*d.z⟩ : Vector3)) base

/-- Apply inverse bind transforms before the current pose. Accumulate each
bone's weighted displacement from rest. Reject invalid weights before sampling. -/
def deform? (bindPose pose : B → Rigid3) (v : Vertex B) : Option Vector3 :=
  if valid v then some (weighted v.rest (fun b =>
    (pose b).point ((bindPose b).inverse.point v.rest) - v.rest) v.weights)
  else none

theorem deform?_isSome (bindPose pose : B → Rigid3) (v : Vertex B) :
    (deform? bindPose pose v).isSome ↔ valid v := by simp [deform?]

/-- The bind pose leaves every valid vertex in place. -/
theorem deform?_bind (pose : B → Rigid3) (v : Vertex B) (ok : valid v) :
    deform? pose pose v = some v.rest := by
  simp only [deform?,ok,↓reduceIte,weighted,Rigid3.point_inverse,Vector3.sub_eq,
    Rat.sub_self,Rat.mul_zero,Rat.add_zero]
  induction v.weights <;> simp_all

end Gamelib.Skinning

namespace Gamelib.Surface

/-- Style relationships between two mesh parts. The tint budget uses squared
byte distances. Shared inputs require a unique binding on both sides. -/
inductive Relation (K : Type) where
  | shader
  | texture (key : K)
  | parameter (key : K)
  | tintWithin (budget : Nat)
  deriving DecidableEq, Repr

variable {G H S T K : Type} [DecidableEq K]

private def sameInput {V : Type} [DecidableEq V] (key : K) (a b : List (K × V)) :=
  let entries := fun (xs : List (K × V)) => xs.filter (fun p => p.1 == key)
  match entries a, entries b with
  | [x], [y] => x.2 == y.2
  | _, _ => false

def Relation.accepts [DecidableEq S] [DecidableEq T] (r : Relation K)
    (a : Visual G (Surface S T K) RGB) (b : Visual H (Surface S T K) RGB) : Bool :=
  match r with
  | .shader => a.material.shader == b.material.shader
  | .texture k => sameInput k a.material.textures b.material.textures
  | .parameter k => sameInput k a.material.parameters b.material.parameters
  | .tintWithin n => a.color.distanceSq b.color ≤ n

end Gamelib.Surface
