import Gamelib.Verification.Model
import Gamelib.Verification.Search
import Gamelib.Core.Probability

namespace Gamelib

/-- A playable instance has a route to a goal from each reachable state. -/
def Model.playable {S : Type} [DecidableEq S] [Hashable S] (m : Model S) (start : S) (goal : S → Bool) :=
  m.holds start (.ag (.ef (.atom goal))) == some true

structure GeneratorAudit (A : Type) where
  rejected : List (A × List String)
  acceptance : Rat
  kinds : Nat
  diversity : Rat
  deriving Repr, DecidableEq

namespace Distribution
variable {A K : Type} (d : Distribution A)

def passing (rules : List (Check A)) :=
  d.given fun a => (Check.failures rules a).isEmpty

/-- Expected fraction of passing draws and probability that two independent
passing draws have different signatures. Diversity is zero without a passing draw. -/
def audit [DecidableEq K] (rules : List (Check A)) (signature : A → K) : GeneratorAudit A :=
  let rejected := d.entries.filterMap fun (a,w) =>
    let failures := Check.failures rules a
    if w == 0 || failures.isEmpty then none else some (a,failures)
  let acceptance := d.probability fun a => (Check.failures rules a).isEmpty
  match d.passing rules with
  | none => ⟨rejected,acceptance,0,0⟩
  | some valid =>
    let groups := (valid.map signature).compact
    let weights := groups.entries.map Prod.snd
    let squares := (weights.map (fun w => w*w)).sum
    ⟨rejected,acceptance,weights.length,1 - ((squares : Nat) : Rat) / (((weights.sum : Nat) : Rat)^2)⟩

theorem passing_sound (rules : List (Check A)) (valid : Distribution A)
    (h : d.passing rules = some valid) (a : A) (w : Nat) (member : (a,w) ∈ valid.entries) :
    ∀ r ∈ rules, r.test a = true := by
  unfold passing given at h
  dsimp only at h
  split at h
  · cases h
    apply (Check.failures_iff rules a).mp
    simpa using (List.mem_filter.mp member).2
  · contradiction

end Distribution
end Gamelib
