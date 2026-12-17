import Gamelib.Core.Foundation.Types
/-! Each project supplies its own entities, relations and properties. -/
namespace Gamelib

structure Graph (Id Tag Rel : Type) where
  nodes : List Id
  has : Id → Tag → Bool
  link : Id → Rel → Id → Bool

inductive Rule (Tag Rel : Type) where
  | has (tag : Tag)
  | both (a b : Rule Tag Rel)
  | needs (relation : Rel) (target : Rule Tag Rel)
  | whenTrue (condition requirement : Rule Tag Rel)

variable {Id Tag Rel : Type} (g : Graph Id Tag Rel)

def check (x : Id) : Rule Tag Rel → Bool
  | .has t => g.has x t
  | .both a b => check x a && check x b
  | .needs r p => g.nodes.any fun y => g.link x r y && check y p
  | .whenTrue a b => !check x a || check x b

/-- Apply the rule to every registered node. -/
def Valid (rule : Rule Tag Rel) : Prop :=
  ∀ x ∈ g.nodes, check g x rule = true

def violations (rule : Rule Tag Rel) : List Id :=
  g.nodes.filter fun x => !check g x rule

theorem valid_iff_no_violations (rule : Rule Tag Rel) :
    Valid g rule ↔ violations g rule = [] := by
  simp [Valid, violations, List.filter_eq_nil_iff]

/-- Every qualifying node needs a related node satisfying the target requirement. -/
def requires (condition : Rule Tag Rel) (r : Rel) (p : Rule Tag Rel) :
    Rule Tag Rel := .whenTrue condition (.needs r p)

theorem requires_iff (condition : Rule Tag Rel) (r : Rel) (p : Rule Tag Rel) :
    Valid g (requires condition r p) ↔
      ∀ x ∈ g.nodes, check g x condition = true →
        ∃ y ∈ g.nodes, g.link x r y = true ∧ check g y p = true := by
  simp [Valid, requires, check, List.any_eq_true, Bool.or_eq_true]
  constructor
  · intro h x hx hc
    exact (h x hx).resolve_left (by simp [hc])
  · intro h x hx
    cases hc : check g x condition with
    | false => exact .inl rfl
    | true => exact .inr (h x hx hc)

end Gamelib

namespace Gamelib

/-- Constrain how many sources participate, how many targets each source has,
and which rule every linked target must meet. Both ranges are inclusive. -/
structure LinkRule (Tag Rel : Type) where
  source : Rule Tag Rel
  sources : Interval Nat
  relation : Rel
  targets : Interval Nat
  target : Rule Tag Rel

namespace Graph
variable {I T R : Type} (g : Graph I T R) (r : LinkRule T R)

def sources := g.nodes.filter fun i => check g i r.source
def targets (i : I) := g.nodes.filter (g.link i r.relation)

def wrongTargets (i : I) := (g.targets r i).filter fun j => !check g j r.target
def wrongCounts := (g.sources r).filter fun i => !decide (r.targets.contains (g.targets r i).length)

def accepts [DecidableEq I] :=
  decide g.nodes.Nodup && decide (r.sources.contains (g.sources r).length) &&
  (g.wrongCounts r).isEmpty && (g.sources r).all fun i => (g.wrongTargets r i).isEmpty

theorem accepts_iff [DecidableEq I] :
    g.accepts r ↔ g.nodes.Nodup ∧ r.sources.contains (g.sources r).length ∧
      ∀ i ∈ g.nodes, check g i r.source →
        r.targets.contains (g.targets r i).length ∧
        ∀ j ∈ g.nodes, g.link i r.relation j → check g j r.target := by
  simp [accepts,wrongTargets,wrongCounts,List.filter_eq_nil_iff,sources,targets,and_assoc]
  grind

end Graph
end Gamelib
