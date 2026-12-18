import Gamelib.Logic.DesignDoc

/-! Compose checks over heterogeneous subsystems and keep rule keys in diagnostics. -/

namespace Gamelib

/-- Each key names a check in the shared design. Supply distinct keys for
unambiguous evidence and revision tracking. -/
structure RuleSuite (K D : Type) where
  rules : List (K × Check D)

namespace RuleSuite
variable {K D A B : Type}

/-- Reuse the same rules on a field or a derived view of a larger design. -/
def on (suite : RuleSuite K D) (read : A → D) : RuleSuite K A :=
  ⟨suite.rules.map fun (k,r) => (k,r.on read)⟩

def combine (left right : RuleSuite K D) : RuleSuite K D := ⟨left.rules ++ right.rules⟩

def checks (suite : RuleSuite K D) := suite.rules.map Prod.snd

def valid (suite : RuleSuite K D) (d : D) : Prop := ∀ r ∈ suite.rules, r.2.test d = true

theorem valid_mk (rules : List (K × Check D)) (d : D) :
    (RuleSuite.mk rules).valid d ↔ rules.all (fun r => r.2.test d) :=
  List.all_eq_true.symm

theorem on_iff (suite : RuleSuite K D) (read : A → D) (a : A) :
    (suite.on read).valid a ↔ suite.valid (read a) := by
  simp only [valid,on,List.forall_mem_map,Check.on]

theorem combine_iff (left right : RuleSuite K D) (d : D) :
    (left.combine right).valid d ↔ left.valid d ∧ right.valid d := by
  simp only [valid,combine,List.forall_mem_append]

/-- Collect every failure in case order, then rule order. Case identifiers
let a caller trace failures even if different checks share the same message. -/
def audit (suite : RuleSuite K D) (cases : List (A × D)) : List (A × K × String) :=
  cases.flatMap fun (a,d) => suite.rules.filterMap fun (k,r) =>
    if r.test d then none else some (a,k,r.message)

theorem audit_empty_iff (suite : RuleSuite K D) (cases : List (A × D)) :
    suite.audit cases = [] ↔ ∀ c ∈ cases, suite.valid c.2 := by
  simp [audit,valid,List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff]

/-- A suite with no supplied cases yields only unchecked rows. -/
def evidence (suite : RuleSuite K D) (source : String) (cases : List D) :=
  suite.rules.map fun (k,r) => DesignDoc.checked k r source cases

/-- Retain only repairs that satisfy all rules on the shared design. -/
def repairs (suite : RuleSuite K D) (candidates : List (A × D)) :=
  DesignDoc.repairs suite.checks candidates

theorem mem_repairs (suite : RuleSuite K D) (cs : List (A × D)) (a : A) (d : D) :
    (a,d) ∈ suite.repairs cs ↔ (a,d) ∈ cs ∧ suite.valid d := by
  simp only [repairs,DesignDoc.mem_repairs,checks,valid,List.forall_mem_map]

end RuleSuite
end Gamelib
