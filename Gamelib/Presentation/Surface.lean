import Gamelib.Core.Foundation.Types
import Gamelib.Core.IndexedSearch
import Gamelib.Presentation.Representation.Basic
import Gamelib.Presentation.RGB

/-! Check the declared material and texture bindings of a visual asset.
These checks read author metadata. They do not sample textures or run shaders. -/

namespace Gamelib

namespace Surface

/-- How the shader should interpret the sampled channel values. -/
inductive Encoding where
  | srgb | linear | data
  deriving DecidableEq, Repr

/-- A texture reference with its UV set and sampler settings. -/
structure Texture (T : Type) where
  id : T
  encoding : Encoding
  uv : Nat := 0
  nearest : Bool := false
  deriving DecidableEq, Repr

/-- Parameter types retain the distinction between a switch and a numeric value. -/
inductive Value where
  | scalar (value : Rat)
  | toggle (enabled : Bool)
  | color (value : RGB)
  deriving DecidableEq, Repr

end Surface

/-- Use as the material of a `Visual`. The project supplies shader IDs, texture
IDs and input names. Texture and parameter bindings use separate lists. -/
structure Surface (S T K : Type) where
  shader : S
  textures : List (K × Surface.Texture T) := []
  parameters : List (K × Surface.Value) := []
  deriving DecidableEq, Repr

namespace Surface

/-- Style requirements for a particular shader, texture, parameter or base tint. -/
inductive Rule (S T K : Type) where
  | shader (expected : S)
  | texture (key : K) (expected : Texture T)
  | parameter (key : K) (expected : Value)
  | scalar (key : K) (allowed : Interval Rat)
  | palette (colors : List RGB)

/-- For a failed binding, return every matching declaration in input order.
An empty list means the input was missing. -/
inductive Issue (S T K : Type) where
  | shader (actual : S)
  | texture (key : K) (actual : List (Texture T))
  | parameter (key : K) (actual : List Value)
  | tint (actual : RGB)
  deriving DecidableEq, Repr

variable {G S T K : Type} [DecidableEq S] [DecidableEq T] [DecidableEq K]

private def bindings {A : Type} (rows : List (K × A)) (k : K) :=
  rows.filterMap fun (j,x) => if j = k then some x else none

/-- Each requested binding must occur exactly once, even if repeated values
agree. Scalar bounds include both endpoints. Unmentioned inputs are unrestricted. -/
def Rule.issue? (r : Rule S T K) (v : Visual G (Surface S T K) RGB) : Option (Issue S T K) :=
  match r with
  | .shader s => if v.material.shader = s then none else some (.shader v.material.shader)
  | .texture k expected =>
    let xs := bindings v.material.textures k
    if xs = [expected] then none else some (.texture k xs)
  | .parameter k expected =>
    let xs := bindings v.material.parameters k
    if xs = [expected] then none else some (.parameter k xs)
  | .scalar k bounds =>
    let xs := bindings v.material.parameters k
    match xs with
    | [.scalar x] => if bounds.contains x then none else some (.parameter k xs)
    | _ => some (.parameter k xs)
  | .palette colors => if v.color ∈ colors then none else some (.tint v.color)

variable (rules : List (Rule S T K)) (v : Visual G (Surface S T K) RGB)

/-- Return all failures with zero-based rule positions, preserving repeated rules. -/
def issues : List (Nat × Issue S T K) :=
  filterMapIndexed (fun r i => (r.issue? v).map (i,·)) 0 rules

theorem mem_issues (i : Nat) (issue : Issue S T K) :
    (i,issue) ∈ issues rules v ↔ ∃ r, rules[i]? = some r ∧ r.issue? v = some issue := by
  simp only [issues,mem_filterMapIndexed,Option.map_eq_some_iff,Prod.mk.injEq,Nat.zero_add]
  grind

theorem issues_eq_nil_iff : issues rules v = [] ↔ ∀ r ∈ rules, r.issue? v = none := by
  simp [issues,filterMapIndexed_eq,List.filterMap_eq_nil_iff,Prod.forall,List.mem_iff_getElem?]
  exact ⟨fun h r i m => h r i i r m rfl rfl,fun h r _ i _ m e _ => h r i (e ▸ m)⟩

end Surface
end Gamelib
