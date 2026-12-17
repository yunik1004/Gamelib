import Gamelib.Core.Foundation.Checks
import Gamelib.Simulation.Dynamics.Reachability
namespace Gamelib

structure Specification (Design : Type) where
  intent : String
  requirements : List (Requirement Design)
  review : List String := []

def Specification.Valid {D : Type} (spec : Specification D) (d : D) : Prop :=
  ∀ r ∈ spec.requirements, r.holds d

def objective {S A E : Type} (p : S → Prop) : Requirement (System S A E) :=
  ⟨"reachable objective", fun m => ∃ s, m.Reachable s ∧ p s⟩

def invariant {S A E : Type} (p : S → Prop) : Requirement (System S A E) :=
  ⟨"state invariant", fun m => ∀ s, m.Reachable s → p s⟩

/-- Relational designs allow multiple outcomes or continuous time. History may be a function, a finite log or an infinite stream. -/
structure Rulebook (Design History : Type) where
  possible : Design → History → Prop
  obligations : List (String × (Design → History → Prop))
  review : List String := []

def Rulebook.Valid {D H : Type} (r : Rulebook D H) (d : D) : Prop :=
  (∃ h, r.possible d h) ∧
  ∀ h, r.possible d h → ∀ rule ∈ r.obligations, rule.2 d h

end Gamelib

namespace Gamelib.Specification
variable {D T : Type}

def ofChecks (intent : String) (rules : List (Check D)) (review : List String := []) :
    Specification D := ⟨intent,rules.map Check.toRequirement,review⟩

theorem ofChecks_iff (intent : String) (rules : List (Check D)) (review : List String) (d : D) :
    (ofChecks intent rules review).Valid d ↔ Check.failures rules d = [] := by
  simp [Valid,ofChecks,Check.toRequirement,Check.failures_iff]

def on (spec : Specification D) (read : T → D) : Specification T :=
  ⟨spec.intent,spec.requirements.map (fun r => ⟨r.label,r.holds ∘ read⟩),spec.review⟩

theorem on_iff (spec : Specification D) (read : T → D) (t : T) :
    (spec.on read).Valid t ↔ spec.Valid (read t) := by simp [Valid,on]

def combine (a b : Specification D) : Specification D :=
  ⟨a.intent ++ " / " ++ b.intent,a.requirements ++ b.requirements,a.review ++ b.review⟩

theorem combine_iff (a b : Specification D) (d : D) :
    (a.combine b).Valid d ↔ a.Valid d ∧ b.Valid d := by
  simp only [Valid,combine,List.forall_mem_append]

end Gamelib.Specification

namespace Gamelib

structure HistoryReport (H : Type) where
  possible : List H
  violations : List (H × List String)
  deriving Repr, DecidableEq

def HistoryReport.passed {H : Type} (r : HistoryReport H) :=
  !r.possible.isEmpty && r.violations.isEmpty

namespace Rulebook
variable {D H : Type} (allowed : D → H → Bool) (rules : List (Check (D × H)))

def ofChecks (review : List String := []) : Rulebook D H :=
  ⟨fun d h => allowed d h,rules.map (fun r => (r.message,fun d h => r.test (d,h))),review⟩

/-- Impossible histories cannot witness validity or generate failures. -/
def audit (d : D) (sample : List H) : HistoryReport H :=
  let possible := sample.filter (allowed d)
  let rows := possible.map fun h => (h,Check.failures rules (d,h))
  ⟨possible,rows.filter fun row => !row.2.isEmpty⟩

theorem audit_iff (d : D) (sample : List H) :
    (audit allowed rules d sample).passed ↔
      (∃ h ∈ sample, allowed d h) ∧
      ∀ h ∈ sample, allowed d h → ∀ r ∈ rules, r.test (d,h) := by
  simp [HistoryReport.passed,audit,List.filter_eq_nil_iff]
  grind [Check.failures_iff]

/-- Upgrade a sample to a universal result only with a coverage proof. -/
theorem exhaustive_iff (d : D) (sample : List H) (review : List String)
    (covers : ∀ h, allowed d h → h ∈ sample) :
    (audit allowed rules d sample).passed ↔ (ofChecks allowed rules review).Valid d := by
  rw [audit_iff]
  simp [Valid,ofChecks]
  grind

end Rulebook
end Gamelib
