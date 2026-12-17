import Gamelib.Presentation.Assembly.Pairs
import Gamelib.Simulation.Dynamics.Basic

/-! Check mount rules in one state or across a single accepted action. -/

namespace Gamelib

/-- State-specific mounts and directed comparisons across accepted actions. -/
structure MountPlan (S A E I K D R C : Type) where
  parts : S → Assembly I K D
  accept : R → Asset I D → Bool
  rules : S → List (MountSpec I K R)
  compare : C → Asset I D → Asset I D → Bool
  changes : S → A → Change S E → List (MountPair I K C)

namespace MountPlan
variable {S A E I K D R C : Type} [DecidableEq I] [DecidableEq K]
  (p : MountPlan S A E I K D R C)

def audit (s : S) := (p.parts s).audit p.accept (p.rules s)

def auditStep (s : S) (a : A) (out : Change S E) :=
  (p.parts s).auditChange p.compare (p.parts out.state) p.accept
    (p.rules s) (p.rules out.state) (p.changes s a out)

def ValidStep (s : S) (a : A) (out : Change S E) : Prop :=
  p.audit s = [] ∧ p.audit out.state = [] ∧
    ∀ pair ∈ p.changes s a out, (p.parts s).MeetsAcross p.compare (p.parts out.state) pair

theorem auditStep_iff (s : S) (a : A) (out : Change S E) :
    p.auditStep s a out = [] ↔ p.ValidStep s a out :=
  Assembly.auditChange_iff ..

/-- Require each listed root before checking the existing mount rules. -/
def requireRoots (roots : S → List I) : MountPlan S A E I K D R C :=
  {p with rules := fun s =>
    ((roots s).map fun i => {root := i, path := []}) ++ p.rules s}

variable (roots : S → List I)

theorem requireRoots_audit (s : S) :
    (p.requireRoots roots).audit s = [] ↔ p.audit s = [] ∧
      ∀ i ∈ roots s, ((p.parts s).findPart i).isSome := by
  simp [audit,requireRoots,Assembly.audit_iff,List.mem_append,or_imp,forall_and,
    Assembly.Meets,Option.isSome_iff_exists]
  grind

end MountPlan
end Gamelib
