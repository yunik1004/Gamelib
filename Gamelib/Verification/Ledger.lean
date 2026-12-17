import Gamelib.Core.Foundation.Lists
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Reachability.Result
import Gamelib.Simulation.Exchange.Basic
import Gamelib.Verification.Observation.Coverage
import Gamelib.Verification.ReplayAudit.Basic
import Gamelib.Verification.Ledger.Indexed

namespace Gamelib

/-- Each recorded event can debit or credit several item kinds in order. -/
structure Ledger (S E K : Type) where
  items : S → List K
  entries : E → List (Exchange K)

namespace Ledger
variable {S A E K : Type} [DecidableEq K] (book : Ledger S E K) (game : System S A E)

def stock (s : S) := Exchange.inventory (book.items s)

def issue (s : S) (_ : A) (result : Option (Change S E)) : Option (LedgerIssue K) :=
  result.bind fun out => Exchange.discrepancy? (book.items s) (book.items out.state)
    (out.signals.flatMap book.entries)

def diagnose (path : List A) := game.firstInputIssue book.issue game.initial path

/-- Require the declared opening counts before checking the event stream. -/
def audit (opening : List K) : ReplayAudit S A E (LedgerIssue K) where
  initial s := Exchange.discrepancy? opening (book.items s) []
  step s a out := book.issue s a (some out)

/-- Check the declared opening and each accepted transition using hash maps
for item counts and exchange balances. -/
def auditIndexed [Hashable K] (opening : List K) : ReplayAudit S A E (LedgerIssue K) where
  initial s := Exchange.discrepancyIndexed? opening (book.items s) []
  step s _ out := Exchange.discrepancyIndexed? (book.items s) (book.items out.state)
    (out.signals.flatMap book.entries)

theorem auditIndexed_eq [Hashable K] (opening : List K) :
    book.auditIndexed (A := A) opening = book.audit opening := by
  simp [auditIndexed, audit, issue, Exchange.discrepancyIndexed_eq]

private theorem settle_replay
    (valid : ∀ s, game.Reachable s → ∀ a c, game.step s a = some c → book.issue s a (some c) = none)
    {path : List A} {out : Change S E} (run : game.replay path = some out) :
    Exchange.run (book.stock game.initial) (out.signals.flatMap book.entries) =
      some (book.stock out.state) := by
  refine game.runFrom_induct (fun s _ c =>
    Exchange.run (book.stock s) (c.signals.flatMap book.entries) = some (book.stock c.state))
    (fun _ _ => rfl) ?_ .start run
  intro s seen a next step rest last _ ih
  have paid := valid _ seen _ _ step
  simp [issue,Exchange.discrepancy_none] at paid
  simp only [List.flatMap_append,Exchange.run_append,stock,paid,Option.bind_some]
  exact ih

/-- Settlement starts from the specified inventory, including on an empty replay. -/
theorem balance_of_valid {opening : List K} (valid : (book.audit opening).Valid game)
    {path : List A} {out : Change S E} (run : game.replay path = some out) :
    Exchange.run (Exchange.inventory opening) (out.signals.flatMap book.entries) =
      some (book.stock out.state) := by
  have start : Exchange.inventory opening = book.stock game.initial :=
    Option.some.inj ((Exchange.discrepancy_none opening (book.items game.initial) []).mp valid.1)
  rw [start]
  exact book.settle_replay game valid.2 run

variable [DecidableEq S] [Hashable S] [DecidableEq A]

def findIssue (actions : List A) (limit : Nat) := game.findInputIssue book.issue actions limit

theorem findIssue_spec (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧ (book.diagnose game path).isSome)
      limit (book.findIssue game actions limit) :=
  game.findInputIssue_sound book.issue actions limit

theorem findIssue_last {actions : List A} {limit : Nat} {path : List A}
    (found : book.findIssue game actions limit = .found path) :
    ∃ setup a before out err, path = setup ++ [a] ∧ game.replay setup = some before ∧
      game.step before.state a = some out ∧ book.diagnose game path = some err ∧
      Exchange.discrepancy? (book.items before.state) (book.items out.state)
        (out.signals.flatMap book.entries) = some err := by
  obtain ⟨setup,a,before,err,eq,run,bad,first⟩ := game.findInputIssue_last book.issue found
  cases step : game.step before.state a with
  | none => simp [issue,step] at bad
  | some out =>
    exact ⟨setup,a,before,out,err,eq,run,step,first,by simpa [issue,step] using bad⟩

/-- Successful replays settle to exactly the observed final inventory,
including kinds absent from both snapshots. -/
theorem replay_balance {actions : List A} {limit : Nat}
    (clear : book.findIssue game actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a c, game.step s a = some c → a ∈ actions)
    {path : List A} {out : Change S E} (run : game.replay path = some out) :
    Exchange.run (book.stock game.initial) (out.signals.flatMap book.entries) =
      some (book.stock out.state) := by
  exact book.settle_replay game
    (fun _ seen _ _ step => game.findInputIssue_unreachable book.issue clear covers seen step) run

end Ledger
end Gamelib

namespace Gamelib.Ledger
variable {I S E K : Type} [DecidableEq I] (owners : S → List I)
  (holdings : I → S → List K) (entries : E → List (Exchange (I × K)))

/-- Keep each owner's balance separate. Repeated owner IDs contribute once. -/
def byOwner : Ledger S E (I × K) where
  items s := (owners s).eraseDups.flatMap fun i => (holdings i s).map (i, ·)
  entries := entries

theorem byOwner_items (s : S) :
    ((byOwner owners holdings entries).items s).map Prod.snd =
      (owners s).eraseDups.flatMap fun i => holdings i s := by
  simp [byOwner,List.map_flatMap,Function.comp_def]

variable [DecidableEq K]

private theorem count_tagged (i j : I) (k : K) (xs : List K) :
    ((xs.map (j, ·)).count (i,k)) = if i = j then xs.count k else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : i = j
    · subst j
      by_cases e : x = k <;> simp [ih,e]
    · simp [ih,h,Ne.symm h]

theorem byOwner_stock (s : S) (i : I) (k : K) :
    (byOwner owners holdings entries).stock s (i,k) =
      if i ∈ owners s then (holdings i s).count k else 0 := by
  have aux (ids : List I) (unique : ids.Nodup) :
      (ids.flatMap fun j => (holdings j s).map (j, ·)).count (i,k) =
        if i ∈ ids then (holdings i s).count k else 0 := by
    induction ids with
    | nil => simp
    | cons j rest ih =>
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
      rw [List.flatMap_cons,List.count_append,count_tagged,ih tail]
      by_cases same : i = j
      · subst j
        simp [absent]
      · simp [same]
  simpa [byOwner,stock,Exchange.inventory] using aux _ (eraseDups_nodup (owners s))

end Gamelib.Ledger
