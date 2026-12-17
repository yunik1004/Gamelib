import Gamelib.Presentation.Assembly.Basic

namespace Gamelib

/-- Move one attachment and its descendants to a vacant slot. -/
structure Relocation (I K : Type) where
  source : MountPath I K
  target : MountPath I K
  deriving Repr, DecidableEq

namespace Relocation
variable {I K : Type} [DecidableEq I] [DecidableEq K] (m : Relocation I K)

/-- Replace the source prefix and retain the relative path of each child. -/
def rebase (q : MountPath I K) : MountPath I K :=
  if m.source.root = q.root ∧ m.source.path <+: q.path then
    ⟨m.target.root,m.target.path ++ q.path.drop m.source.path.length⟩
  else q

theorem rebase_child (tail : List K) :
    m.rebase ⟨m.source.root,m.source.path ++ tail⟩ =
      ⟨m.target.root,m.target.path ++ tail⟩ := by
  simp [rebase,List.prefix_append]

theorem rebase_other (q : MountPath I K)
    (outside : ¬(m.source.root = q.root ∧ m.source.path <+: q.path)) :
    m.rebase q = q := by simp [rebase,outside]

end Relocation
end Gamelib
