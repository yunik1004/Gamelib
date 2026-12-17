import Gamelib.Core.Foundation.Types
import Gamelib.Verification.Search.Trace
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Logic.Contract
import Gamelib.Verification.Observation.Coverage

/-! Search accepted histories for contract failures and recover the first failed step. -/

namespace Gamelib
namespace System
variable {S A E : Type} (m : System S A E)

/-- Check contracts on accepted actions. Use disagreement to diagnose rejected inputs. -/
def breach (choices : List A) (limit : Nat) (rules : List (Contract S A E)) :=
  (m.counterexample choices limit fun t => (m.monitor rules t.actions).isOk).bind fun t =>
    match m.monitor rules t.actions with
    | .error failure => some (t.actions,failure)
    | .ok _ => none

private def contractIssue (rules : List (Contract S A E)) (s : S) (a : A) :
    Option (Change S E) → Option Unit
  | none => none
  | some out => if rules.all (fun r => r.test s a out) then none else some ()

private theorem issue_iff_monitor (rules : List (Contract S A E)) (i : Nat)
    {s : S} {path : List A} {out : Change S E} (run : m.runFrom s path = some out) :
    (m.firstInputIssue (contractIssue rules) s path).isSome ↔
      ∃ f, m.monitorFrom rules i s path = .error f := by
  induction path generalizing s i out with
  | nil => simp [firstInputIssue,monitorFrom]
  | cons a rest ih =>
    obtain ⟨c,last,step,tail,rfl⟩ := m.runFrom_cons_iff.mp run
    by_cases pass : ∀ r ∈ rules, r.test s a c = true
    · simp [firstInputIssue,contractIssue,step,monitorFrom,ite_eq_left pass]
      rw [ih (i+1) tail]
      cases m.monitorFrom rules (i+1) c.state rest <;> simp [Functor.map,Except.map]
    · simp [firstInputIssue,contractIssue,step,monitorFrom,ite_eq_right pass,throw]
      exact ⟨_,rfl⟩

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- Find a shortest accepted replay that violates a contract. Rejected actions
stop their branch without counting as contract failures. -/
def findBreach (choices : List A) (limit : Nat) (rules : List (Contract S A E)) :=
  m.findInputIssue (contractIssue rules) choices limit

/-- The recording uses only listed inputs, replays successfully and fails monitoring. -/
def Breaches (choices : List A) (rules : List (Contract S A E)) (path : List A) : Prop :=
  (∀ a ∈ path, a ∈ choices) ∧ (∃ out, m.replay path = some out) ∧
    ∃ f, m.monitor rules path = .error f

theorem findBreach_sound (choices : List A) (limit : Nat) (rules : List (Contract S A E)) :
    RouteResult.Spec (m.Breaches choices rules) limit (m.findBreach choices limit rules) := by
  have spec := m.findInputIssue_sound (contractIssue rules) choices limit
  have detect : ∀ path, m.Breaches choices rules path →
      (∀ a ∈ path, a ∈ choices) ∧
      (m.firstInputIssue (contractIssue rules) m.initial path).isSome := by
    rintro path ⟨allowed,⟨out,run⟩,failed⟩
    exact ⟨allowed,(m.issue_iff_monitor rules 1 run).mpr failed⟩
  unfold findBreach
  cases result : m.findInputIssue (contractIssue rules) choices limit <;> rw [result] at spec
  case found path =>
    obtain ⟨⟨allowed,issue⟩,bound,shortest⟩ := spec
    obtain ⟨setup,a,out,_,rfl,run,hit,_⟩ := m.findInputIssue_last (contractIssue rules) result
    cases step : m.step out.state a with
    | none => simp [contractIssue,step] at hit
    | some c =>
      have replay : m.replay (setup ++ [a]) = some ⟨c.state,out.signals ++ c.signals⟩ := by
        unfold replay at run ⊢
        simp [run_append,run,runFrom,step]
      exact ⟨⟨allowed,⟨_,replay⟩,(m.issue_iff_monitor rules 1 replay).mp issue⟩,
        bound,fun xs h => shortest xs (detect xs h)⟩
  case unreachable => exact fun xs h => spec xs (detect xs h)
  case cutoff => exact fun xs h => spec xs (detect xs h)
  case invalidCertificate => trivial

/-- With full input coverage, an unreachable verdict proves each contract on
every accepted transition from every reachable state. -/
theorem findBreach_unreachable {choices : List A} {limit : Nat} {rules : List (Contract S A E)}
    (clean : m.findBreach choices limit rules = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ choices)
    {s : S} (reachable : m.Reachable s) {a : A} {c : Change S E}
    (step : m.step s a = some c) : ∀ r ∈ rules, r.test s a c = true := by
  have pass := m.findInputIssue_unreachable (contractIssue rules) clean covers reachable step
  simpa [contractIssue] using pass

/-- Monitoring a shortest witness reports the last action and all failed labels. -/
theorem findBreach_last {choices : List A} {limit : Nat} {rules : List (Contract S A E)}
    {path : List A} (found : m.findBreach choices limit rules = .found path) :
    ∃ f c, m.monitor rules path = .error f ∧ f.index = path.length ∧
      f.outcome = some c ∧ f.violations ≠ [] ∧
      f.violations = (rules.filter fun r => !r.test f.before f.action c).map Contract.label := by
  have spec := m.findBreach_sound choices limit rules
  rw [found] at spec
  obtain ⟨⟨allowed,⟨out,run⟩,f,failed⟩,_,_⟩ := spec
  have eq := m.monitorFoldFrom_eq rules (fun (_ : Unit) _ => ()) 1 m.initial () path
  unfold monitor at failed
  rw [failed] at eq
  cases fold : m.monitorFoldFrom rules (fun (_ : Unit) _ => ()) 1 m.initial () path with
  | ok v => rw [fold] at eq; contradiction
  | error pair =>
    obtain ⟨g,⟨⟩⟩ := pair
    rw [fold] at eq
    have : g = f := Except.error.inj eq
    subst g
    obtain ⟨prior,rest,signals,rfl,index,checked,_,step,reason⟩ := m.monitorFoldFrom_error fold
    have before := m.monitored_run rules checked
    cases h : f.outcome with
    | none =>
      simp [replay,run_append,before,runFrom,step,h] at run
    | some c =>
      rw [h] at step reason
      obtain ⟨nonempty,labels⟩ := reason
      have bad : ¬ ∀ r ∈ rules, r.test f.before f.action c = true := by
        intro pass
        apply nonempty
        rw [labels]
        simpa [List.filter_eq_nil_iff] using pass
      have search := m.findInputIssue_sound (contractIssue rules) choices limit
      unfold findBreach at found
      rw [found] at search
      have bound := search.2.2 (prior ++ [f.action]) ⟨by
        intro a mem
        apply allowed
        simp at mem ⊢
        grind,m.input_issue_at_end (contractIssue rules) before step (by simp [contractIssue,ite_eq_right bad])⟩
      have empty : rest = [] := by simpa using bound
      exact ⟨f,c,failed,by simp [empty,index,Nat.add_comm],h,nonempty,labels⟩

end System
end Gamelib
