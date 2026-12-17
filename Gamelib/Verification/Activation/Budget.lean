import Gamelib.Verification.Activation.Path

/-! Limit the number of key presses needed to activate each required action.
The search depth for reaching a screen is separate from its press budgets. -/

namespace Gamelib

/-- A shortest route over budget, an unreachable action, or an inconclusive search. -/
structure ActivationBudgetIssue (A K : Type) where
  action : A
  budget : Nat
  route : RouteResult K
  deriving Repr, DecidableEq

namespace Panel
variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K] [DecidableEq A] [Hashable I]
  (p : Panel I S P A) (game : System S A E) (plan : FocusPlan I S K A)
  (keys : List K) (budgets : S → List (A × Nat))

private def checkBudget (x : S × I) (row : A × Nat) : Option (ActivationBudgetIssue A K) :=
  let route := p.activationPath game plan keys x.1 x.2 row.1
  match route with
  | .found path => if path.length ≤ row.2 then none else some ⟨row.1,row.2,route⟩
  | _ => some ⟨row.1,row.2,route⟩

private theorem checkBudget_none (x : S × I) (row : A × Nat) :
    p.checkBudget game plan keys x row = none ↔
      ∃ path, p.activationPath game plan keys x.1 x.2 row.1 = .found path ∧
        path.length ≤ row.2 := by
  unfold checkBudget
  cases p.activationPath game plan keys x.1 x.2 row.1 <;> simp

/-- Check requirements in list order at a live focus position. Build the controller
first to validate the panel and opening focus. Each budget includes the final activation key.
A cutoff or invalid certificate also stops the scan, without claiming impossibility. -/
def activationBudgetIssue? (x : S × I) :=
  (budgets x.1).findSome? (p.checkBudget game plan keys x)

theorem activationBudgetIssue_eq_none_iff (x : S × I) :
    p.activationBudgetIssue? game plan keys budgets x = none ↔
      ∀ row ∈ budgets x.1, ∃ path,
        p.activationPath game plan keys x.1 x.2 row.1 = .found path ∧ path.length ≤ row.2 := by
  simp only [activationBudgetIssue?,List.findSome?_eq_none_iff,checkBudget_none]

/-- Earlier requirements have certified routes within budget. If the failing
requirement has a route, even its shortest route is too long. -/
theorem activationBudgetIssue_spec {x : S × I} {issue : ActivationBudgetIssue A K}
    (hit : p.activationBudgetIssue? game plan keys budgets x = some issue) :
    (∃ prior rest, budgets x.1 = prior ++ (issue.action,issue.budget) :: rest ∧
      ∀ row ∈ prior, ∃ path,
        p.activationPath game plan keys x.1 x.2 row.1 = .found path ∧ path.length ≤ row.2) ∧
    p.activationPath game plan keys x.1 x.2 issue.action = issue.route ∧
    ∀ path, issue.route = .found path → issue.budget < path.length := by
  obtain ⟨prior,⟨a,n⟩,rest,eq,bad,good⟩ := List.findSome?_eq_some_iff.mp hit
  simp only [checkBudget_none] at good
  simp only [checkBudget] at bad
  cases h : p.activationPath game plan keys x.1 x.2 a <;> simp [h] at bad
  case found =>
    obtain ⟨long,rfl⟩ := bad
    exact ⟨⟨prior,rest,eq,good⟩,h,by simpa using long⟩
  all_goals subst issue; exact ⟨⟨prior,rest,eq,good⟩,h,by simp⟩

/-- A reported overrun rules out every shorter alternative within budget. -/
theorem activationBudgetIssue_over {x : S × I} {a : A} {n : Nat} {path : List K}
    (hit : p.activationBudgetIssue? game plan keys budgets x = some ⟨a,n,.found path⟩) :
    p.Activates game plan keys x.1 x.2 a path ∧
      ∀ other, p.Activates game plan keys x.1 x.2 a other → n < other.length := by
  obtain ⟨_,route,long⟩ := p.activationBudgetIssue_spec game plan keys budgets hit
  have cert := p.activationPath_spec game plan keys x.1 x.2 a
  change p.activationPath game plan keys x.1 x.2 a = .found path at route
  rw [route] at cert
  exact ⟨cert.1,fun other ok => Nat.lt_of_lt_of_le (long _ rfl) (cert.2.2 other ok)⟩

/-- An unreachable action cannot be activated even with a larger press budget. -/
theorem activationBudgetIssue_unreachable {x : S × I} {a : A} {n : Nat}
    (hit : p.activationBudgetIssue? game plan keys budgets x = some ⟨a,n,.unreachable⟩) :
    ∀ path, ¬ p.Activates game plan keys x.1 x.2 a path := by
  have route : p.activationPath game plan keys x.1 x.2 a = .unreachable :=
    (p.activationBudgetIssue_spec game plan keys budgets hit).2.1
  have cert := p.activationPath_spec game plan keys x.1 x.2 a
  rw [route] at cert
  exact cert

variable [BEq S] [Hashable S]

/-- Find a shortest accepted setup leading to a missed or uncertified budget.
Check the opening focus at depth zero. Both searches use the same device keys. -/
def diagnoseActivationBudget (start : I) (keys : List K) (budgets : S → List (A × Nat))
    (limit : Nat) : Except (FocusIssue I) (RouteReport (S × I) K (ActivationBudgetIssue A K)) := do
  let ui ← p.controller game plan start
  return ui.findStateIssue (p.activationBudgetIssue? game plan keys budgets) keys limit

variable {start : I} {keys budgets} {limit : Nat} {ui : System (S × I) K E}
  {report : RouteReport (S × I) K (ActivationBudgetIssue A K)}

private theorem budgetReport_eq
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseActivationBudget game plan start keys budgets limit = .ok report) :
    ui.findStateIssue (p.activationBudgetIssue? game plan keys budgets) keys limit = report := by
  unfold diagnoseActivationBudget at checked
  rw [built] at checked
  exact Except.ok.inj checked

theorem diagnoseActivationBudget_found {path : List K} {x : S × I}
    {issue : ActivationBudgetIssue A K}
    (built : p.controller game plan start = .ok ui)
    (found : p.diagnoseActivationBudget game plan start keys budgets limit =
      .ok (.found path x issue)) :
    ui.endpoint ui.initial path = some x ∧
      p.activationBudgetIssue? game plan keys budgets x = some issue :=
  ui.findStateIssue_found _ _ _ (p.budgetReport_eq game plan built found)

variable [LawfulBEq S]

theorem diagnoseActivationBudget_spec
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseActivationBudget game plan start keys budgets limit = .ok report) :
    ui.RouteSpec keys limit (fun x => (p.activationBudgetIssue? game plan keys budgets x).isSome)
      report.route := by
  rw [← p.budgetReport_eq game plan built checked]
  exact ui.findStateIssue_sound _ _ _

/-- After any setup covered by the report, each required action can be performed
within its own budget, with the game's state change and ordered signals. -/
theorem diagnoseActivationBudget_clear
    (built : p.controller game plan start = .ok ui)
    (checked : p.diagnoseActivationBudget game plan start keys budgets limit = .ok report)
    {path : List K} (bound : report.route.ExcludesThrough limit path.length)
    (allowed : ∀ k ∈ path, k ∈ keys)
    {out : Change (S × I) E} (run : ui.replay path = some out)
    {a : A} {n : Nat} (needed : (a,n) ∈ budgets out.state.1) :
    ∃ presses change i, presses.length ≤ n ∧
      p.Activates game plan keys out.state.1 out.state.2 a presses ∧
      game.step out.state.1 a = some change ∧
      ui.runFrom out.state presses = some ⟨(change.state,i),change.signals⟩ := by
  have cert := p.diagnoseActivationBudget_spec game plan built checked
  have clean : p.activationBudgetIssue? game plan keys budgets out.state = none := by
    apply Option.not_isSome_iff_eq_none.mp
    intro bad
    exact cert.excludes bound (Nat.le_refl _) ⟨allowed,out,run,bad⟩
  obtain ⟨presses,hit,len⟩ :=
    (p.activationBudgetIssue_eq_none_iff game plan keys budgets _).mp clean _ needed
  have route := p.activationPath_spec game plan keys out.state.1 out.state.2 a
  change p.activationPath game plan keys out.state.1 out.state.2 a = .found presses at hit
  rw [hit] at route
  obtain ⟨change,i,step,replay⟩ := route.1.replay built
  exact ⟨presses,change,i,len,route.1,step,replay⟩

end Panel
end Gamelib
