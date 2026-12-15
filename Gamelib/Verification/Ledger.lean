import Gamelib.Simulation.Exchange
import Gamelib.Verification.Observation
import Gamelib.Verification.ReplayAudit
import Gamelib.Verification.Reachability

namespace Gamelib

inductive LedgerIssue (K : Type) where
  | unfunded (index : Nat)
  | count (kind : K) (expected actual : Nat)
  deriving Repr, DecidableEq

namespace Exchange
variable {K : Type} [DecidableEq K]

def inventory (items : List K) : Stock K := fun k => items.count k

private def settleAll (stock : Stock K) : List (Exchange K) → Option (Stock K)
  | [] => some stock
  | e :: es =>
    match e.settleCached stock with
    | none => none
    | some next => settleAll next es

private theorem settleAll_eq (stock : Stock K) (es : List (Exchange K)) :
    settleAll stock es = run stock es := by
  induction es generalizing stock with
  | nil => rfl
  | cons e es ih =>
    rw [settleAll,settleCached_eq,run]
    cases e.settle stock <;> simp [ih]

/-- Compare the declared stock changes with all observed item counts.
The first unpaid exchange has a zero-based index. -/
def discrepancy? (before after : List K) (es : List (Exchange K)) : Option (LedgerIssue K) :=
  match settleAll (inventory before) es with
  | none => some (.unfunded (affordablePrefix (inventory before) es))
  | some stock =>
    ((before ++ after ++ kinds es).eraseDups.find? fun k => stock k != after.count k).map
      fun k => .count k (stock k) (after.count k)

theorem discrepancy_none (before after : List K) (es : List (Exchange K)) :
    discrepancy? before after es = none ↔ run (inventory before) es = some (inventory after) := by
  rw [discrepancy?,settleAll_eq]
  cases h : run (inventory before) es with
  | none => simp
  | some stock =>
    simp only [Option.map_eq_none_iff,List.find?_eq_none,List.mem_eraseDups,
      bne_iff_ne,Decidable.not_not,Option.some.injEq]
    constructor
    · intro agree
      funext k
      by_cases present : k ∈ before ++ after ++ kinds es
      · exact agree k present
      simp at present
      rw [unchanged h present.2.2]
      simp [inventory,List.count_eq_zero_of_not_mem present.1,List.count_eq_zero_of_not_mem present.2.1]
    · rintro rfl
      exact fun _ _ => rfl

theorem discrepancy_count {before after : List K} {es : List (Exchange K)} {k : K} {n m : Nat}
    (hit : discrepancy? before after es = some (.count k n m)) :
    ∃ stock, run (inventory before) es = some stock ∧ stock k = n ∧ after.count k = m ∧ n ≠ m := by
  rw [discrepancy?,settleAll_eq] at hit
  split at hit
  · cases hit
  · rename_i stock ok
    obtain ⟨item,found,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact ⟨stock,ok,rfl,rfl,by simpa using List.find?_some found⟩

theorem discrepancy_unfunded {before after : List K} {es : List (Exchange K)} {index : Nat}
    (hit : discrepancy? before after es = some (.unfunded index)) :
    index < es.length ∧ (run (inventory before) (es.take index)).isSome ∧
      run (inventory before) (es.take (index+1)) = none := by
  rw [discrepancy?,settleAll_eq] at hit
  cases h : run (inventory before) es with
  | some stock =>
    simp only [h] at hit
    obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp hit
    cases bad
  | none =>
    simp [h] at hit
    subst index
    let s := inventory before
    let n := affordablePrefix s es
    have paid := (affordablePrefix_iff s es n).mp (Nat.le_refl _)
    have ok := (run_iff s _).mpr paid.2
    have lt : n < es.length := by
      apply Nat.lt_of_not_ge
      intro le
      rw [List.take_of_length_le le,h] at ok
      contradiction
    refine ⟨lt,ok,?_⟩
    cases next : run s (es.take (n+1)) with
    | none => rfl
    | some out =>
      have impossible := (affordablePrefix_iff s es (n+1)).mpr
        ⟨lt,(run_iff s _).mp (by simp [next])⟩
      exact (Nat.not_succ_le_self n impossible).elim

end Exchange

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

private theorem settle_replay
    (valid : ∀ s, game.Reachable s → ∀ a c, game.step s a = some c → book.issue s a (some c) = none)
    {path : List A} {out : Change S E} (run : game.replay path = some out) :
    Exchange.run (book.stock game.initial) (out.signals.flatMap book.entries) =
      some (book.stock out.state) := by
  have aux (s : S) (seen : game.Reachable s) (xs : List A) (c : Change S E)
      (hit : game.runFrom s xs = some c) :
      Exchange.run (book.stock s) (c.signals.flatMap book.entries) = some (book.stock c.state) := by
    induction xs generalizing s c with
    | nil =>
      simp [System.runFrom] at hit
      subst c
      rfl
    | cons a rest ih =>
      cases step : game.step s a with
      | none => simp [System.runFrom,step] at hit
      | some next =>
        cases tail : game.runFrom next.state rest with
        | none => simp [System.runFrom,step,tail] at hit
        | some last =>
          simp [System.runFrom,step,tail] at hit
          subst c
          have paid := valid _ seen _ _ step
          simp [issue,Exchange.discrepancy_none] at paid
          simp only [List.flatMap_append,Exchange.run_append,stock,paid,Option.bind_some]
          exact ih _ (.next seen step) _ tail
  exact aux _ .start path out run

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
