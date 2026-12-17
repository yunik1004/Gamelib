import Gamelib.Verification.Inquiry.Replay

namespace Gamelib.Inquiry

/-- The first reason a path stopped, or the guess at its leaf. -/
inductive Outcome (Q R H : Type) where
  | guess (value : H)
  | depthLimit (question : Q)
  | unavailable (question : Q)
  | unaffordable (question : Q) (price remaining : Nat)
  | missing (question : Q) (answer : R)
  deriving Repr, DecidableEq

/-- Every answered question in order, including the reply that lacked a branch. -/
structure Trace (Q R H : Type) where
  answers : List (Q × R)
  outcome : Outcome Q R H
  deriving Repr, DecidableEq

variable {Q R S H : Type}

/-- A wrong guess is still a completed run. -/
def Trace.result (t : Trace Q R H) : Option H :=
  match t.outcome with
  | .guess h => some h
  | _ => none

def Trace.spent (t : Trace Q R H) (cost : Q → Nat) :=
  (t.answers.map fun a => cost a.1).sum

variable [DecidableEq R] (reply : Q → S → R) (secret : S → H) (questions : List Q)
  (cost : Q → Nat) [DecidableEq Q]

/-- Check depth, availability and price in that order before asking a question.
Charge for the reply even if its branch is missing. The first matching branch wins. -/
def traceWith (s : S) : Nat → Nat → Tree Q R H → Trace Q R H
  | _, _, .guess h => ⟨[],.guess h⟩
  | 0, _, .ask q _ => ⟨[],.depthLimit q⟩
  | n+1, money, .ask q bs =>
    if q ∉ questions then ⟨[],.unavailable q⟩
    else if money < cost q then ⟨[],.unaffordable q (cost q) money⟩
    else
      let r := reply q s
      match bs.lookup r with
      | none => ⟨[(q,r)],.missing q r⟩
      | some child =>
        let tail := traceWith s n (money - cost q) child
        ⟨(q,r) :: tail.answers,tail.outcome⟩

theorem traceWith_result (s : S) (depth money : Nat) (tree : Tree Q R H) :
    (traceWith reply questions cost s depth money tree).result =
      runWith reply questions cost s depth money tree := by
  induction depth generalizing money tree with
  | zero => cases tree <;> rfl
  | succ n ih =>
    cases tree with
    | guess => rfl
    | ask q bs =>
      by_cases live : q ∈ questions
      · by_cases pay : cost q ≤ money
        · cases h : bs.lookup (reply q s) with
          | none => simp [traceWith,runWith,live,pay,Nat.not_lt.mpr pay,h,Trace.result]
          | some t =>
            simp only [traceWith,runWith,live,pay,Nat.not_lt.mpr pay,h,not_true_eq_false,
              and_self,↓reduceIte,Option.bind_some]
            exact ih _ t
        · simp [traceWith,runWith,live,pay,Nat.lt_of_not_ge pay,Trace.result]
      · simp [traceWith,runWith,live,Trace.result]

/-- Even an incomplete path stays within both limits and records only available
questions and their actual replies. -/
theorem traceWith_spec (s : S) (depth money : Nat) (tree : Tree Q R H) :
    let t := traceWith reply questions cost s depth money tree
    t.answers.length ≤ depth ∧ t.spent cost ≤ money ∧
      ∀ a ∈ t.answers, a.1 ∈ questions ∧ reply a.1 s = a.2 := by
  induction depth generalizing money tree with
  | zero => cases tree <;> simp [traceWith,Trace.spent]
  | succ n ih =>
    cases tree with
    | guess => simp [traceWith,Trace.spent]
    | ask q bs =>
      simp only [traceWith]
      split
      · simp [Trace.spent]
      · rename_i live
        have mem := Decidable.of_not_not live
        split
        · simp [Trace.spent]
        · rename_i pay
          cases bs.lookup (reply q s) with
          | none => simp [Trace.spent,mem,Nat.le_of_not_lt pay]
          | some child =>
            obtain ⟨len,spent,answers⟩ := ih (money - cost q) child
            unfold Trace.spent at spent
            refine ⟨Nat.succ_le_succ len,?_,?_⟩
            · simp only [Trace.spent,List.map_cons,List.sum_cons]
              omega
            · intro a ha
              rcases List.mem_cons.mp ha with rfl | rest
              · exact ⟨mem,rfl⟩
              · exact answers a rest

/-- Record the answers from one run with a question limit and no price constraint. -/
def trace (s : S) (depth : Nat) (tree : Tree Q R H) :=
  traceWith reply questions (fun _ => 0) s depth 0 tree

theorem trace_result (s : S) (depth : Nat) (tree : Tree Q R H) :
    (trace reply questions s depth tree).result = run reply questions s depth tree := by
  rw [trace,traceWith_result,runWith_free]

/-- No scenarios were supplied, or a scenario stopped early or guessed incorrectly. -/
inductive Issue (S Q R H : Type) where
  | empty
  | failed (scenario : S) (expected : H) (path : Trace Q R H)
  deriving Repr, DecidableEq

variable [DecidableEq H]

/-- Test a fixed tree in scenario order. Build a trace only for the first failure.
A clear report certifies the supplied scenarios, including a nonempty input list. -/
def firstIssueWith (cases : List S) (depth money : Nat) (tree : Tree Q R H) :
    Option (Issue S Q R H) :=
  if cases.isEmpty then some .empty else
    (cases.find? fun s => runWith reply questions cost s depth money tree != some (secret s)).map
      fun s => .failed s (secret s) (traceWith reply questions cost s depth money tree)

theorem firstIssueWith_eq_none (cases : List S) (depth money : Nat) (tree : Tree Q R H) :
    firstIssueWith reply secret questions cost cases depth money tree = none ↔
      SolvesWith reply secret questions cost cases depth money tree := by
  by_cases empty : cases = []
  · simp [firstIssueWith,SolvesWith,empty]
  · simp [firstIssueWith,SolvesWith,empty,List.find?_eq_none]

theorem firstIssueWith_eq_empty (cases : List S) (depth money : Nat) (tree : Tree Q R H) :
    firstIssueWith reply secret questions cost cases depth money tree = some .empty ↔
      cases = [] := by
  simp [firstIssueWith,Option.map_eq_some_iff]

/-- The reported path belongs to the first failing scenario. All preceding
scenarios reach their correct guesses under the same limits. -/
theorem firstIssueWith_failed {cases : List S} {depth money : Nat} {tree : Tree Q R H}
    {s : S} {expected : H} {path : Trace Q R H}
    (found : firstIssueWith reply secret questions cost cases depth money tree =
      some (.failed s expected path)) :
    expected = secret s ∧ path = traceWith reply questions cost s depth money tree ∧
      path.result ≠ some expected ∧ ∃ before after, cases = before ++ s :: after ∧
        ∀ x ∈ before, runWith reply questions cost x depth money tree = some (secret x) := by
  unfold firstIssueWith at found
  split at found
  · cases found
  obtain ⟨x,hit,eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  obtain ⟨bad,before,after,eq,good⟩ := List.find?_eq_some_iff_append.mp hit
  refine ⟨rfl,rfl,?_,before,after,eq,?_⟩
  · simpa [traceWith_result] using bad
  · simpa using good

/-- Test a fixed tree with a question limit and no price constraint. -/
def firstIssue (cases : List S) (depth : Nat) (tree : Tree Q R H) :=
  firstIssueWith reply secret questions (fun _ => 0) cases depth 0 tree

theorem firstIssue_eq_none (cases : List S) (depth : Nat) (tree : Tree Q R H) :
    firstIssue reply secret questions cases depth tree = none ↔
      Solves reply secret questions cases depth tree := by
  rw [firstIssue,firstIssueWith_eq_none,solvesWith_free_iff]

theorem firstIssue_failed {cases : List S} {depth : Nat} {tree : Tree Q R H}
    {s : S} {expected : H} {path : Trace Q R H}
    (found : firstIssue reply secret questions cases depth tree = some (.failed s expected path)) :
    expected = secret s ∧ path = trace reply questions s depth tree ∧
      path.result ≠ some expected ∧ ∃ before after, cases = before ++ s :: after ∧
        ∀ x ∈ before, run reply questions x depth tree = some (secret x) := by
  unfold firstIssue at found
  simpa only [trace,runWith_free] using
    firstIssueWith_failed reply secret questions (fun _ => 0) found

end Gamelib.Inquiry
