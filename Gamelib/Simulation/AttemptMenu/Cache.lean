import Std.Data.HashMap
import Gamelib.Simulation.AttemptMenu.Basic

namespace Gamelib.AttemptMenu
variable {S A : Type} (menu : AttemptMenu S A)
variable [DecidableEq S] [Hashable S]

private def children (s : S) (budget : Nat) : List (S × Nat) :=
  (menu.actions s).flatMap fun a =>
    let step := menu.draw s a
    if step.cost ≤ budget then
      step.table.entries.filterMap fun e => if e.2 == 0 then none else some (e.1,budget-step.cost)
    else []

/-- A finite-horizon decision rule. The step receives the values with one fewer
attempt. The direct function also handles goals and the zero-attempt case. -/
structure Recurrence (menu : AttemptMenu S A) (V : Type) where
  direct : S → Nat → Nat → V
  step : S → Nat → Nat → (S → Nat → V) → V
  step_eq : ∀ s b n, ¬menu.goal s →
    direct s b (n+1) = step s b n (fun t c => direct t c n)

namespace Recurrence
variable {menu : AttemptMenu S A} {V : Type} (rule : Recurrence menu V)

private abbrev Table (S V : Type) [DecidableEq S] [Hashable S] :=
  Std.HashMap (S × Nat × Nat) V

private def Accurate (table : Table S V) :=
  ∀ s b n v, table[(s,b,n)]? = some v → v = rule.direct s b n

private def lookup (table : Table S V) (s : S) (b n : Nat) : V :=
  match table[(s,b,n)]? with
  | some result => result
  | none => rule.direct s b n

private theorem lookup_eq {table : Table S V} (ok : rule.Accurate table) :
    rule.lookup table = rule.direct := by
  funext s b n
  unfold lookup
  split
  · exact ok s b n _ (by assumption)
  · rfl

private theorem Accurate.add {rule : Recurrence menu V} {table : Table S V}
    (ok : rule.Accurate table) (s : S) (b n : Nat) :
    rule.Accurate (table.insert (s,b,n) (rule.direct s b n)) := by
  intro t c m v mem
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at mem
  split at mem
  · rename_i eq
    cases eq
    exact (Option.some.inj mem).symm
  · exact ok _ _ _ _ mem

-- An outside query writes only to its own table. Once it reaches a retained
-- key, both the visit and the later scoring step can reuse that decision.
private def known (base : Option (Table S V)) (table : Table S V) (key : S × Nat × Nat) :=
  match base with
  | none => table.contains key
  | some saved => table.contains key || saved.contains key

private def readValue (base : Option (Table S V)) (table : Table S V) (s : S) (b n : Nat) : V :=
  match base with
  | none => rule.lookup table s b n
  | some saved =>
    match table[(s,b,n)]? with
    | some value => value
    | none => rule.lookup saved s b n

private theorem readValue_eq {base : Option (Table S V)} {table : Table S V}
    (valid : ∀ saved ∈ base, rule.Accurate saved) (ok : rule.Accurate table) :
    rule.readValue base table = rule.direct := by
  cases base with
  | none => exact rule.lookup_eq ok
  | some saved =>
    funext s b n
    simp only [readValue, rule.lookup_eq (valid saved (by simp))]
    split
    · exact ok s b n _ (by assumption)
    · rfl

-- Fill successors before scoring the current menu. Each recursive call uses one
-- fewer attempt, even when the price is zero and the state stays unchanged.
private def fill (base : Option (Table S V)) (s : S) (b : Nat) : Nat → Table S V → Table S V
  | 0, table =>
    if known base table (s,b,0) then table else table.insert (s,b,0) (rule.direct s b 0)
  | n+1, table =>
    if known base table (s,b,n+1) then table
    else if menu.goal s then table.insert (s,b,n+1) (rule.direct s b (n+1))
    else
      let ready := (menu.children s b).foldl (fun acc k => fill base k.1 k.2 n acc) table
      ready.insert (s,b,n+1) (rule.step s b n fun t c => rule.readValue base ready t c n)

-- Schedule the parent after its children so a long chain of free draws
-- does not retain one call frame per remaining attempt.
private inductive Work (S : Type) where
  | visit (s : S) (b n : Nat)
  | finish (s : S) (b n : Nat)

private def schedule (s : S) (b n : Nat) (rest : List (Work S)) :=
  (menu.children s b).map (fun k => Work.visit k.1 k.2 n) ++ .finish s b n :: rest

-- This bound counts work in the unshared tree and appears only in the
-- termination proof. The evaluator skips every key already in the table.
private def visitCost (s : S) (b : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => ((menu.children s b).map fun k => visitCost k.1 k.2 n).sum + 2

private def workCost : Work S → Nat
  | .visit s b n => visitCost (menu := menu) s b n
  | .finish .. => 1

private def runWork (base : Option (Table S V)) (table : Table S V) : List (Work S) → Table S V
  | [] => table
  | .finish s b n :: rest =>
    let v := rule.step s b n fun t c => rule.readValue base table t c n
    runWork base (table.insert (s,b,n+1) v) rest
  | .visit s b n :: rest =>
    if known base table (s,b,n) then runWork base table rest
    else match n with
      | 0 => runWork base (table.insert (s,b,0) (rule.direct s b 0)) rest
      | m+1 =>
        if menu.goal s then runWork base (table.insert (s,b,m+1) (rule.direct s b (m+1))) rest
        else runWork base table (schedule (menu := menu) s b m rest)
termination_by jobs => (jobs.map (workCost (menu := menu))).sum
decreasing_by
  all_goals simp only [schedule, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, workCost]
  all_goals first | omega | (rw [visitCost]; omega) | (cases n <;> rw [visitCost] <;> omega)

private def perform (base : Option (Table S V)) (table : Table S V) : Work S → Table S V
  | .visit s b n => rule.fill base s b n table
  | .finish s b n =>
    table.insert (s,b,n+1) (rule.step s b n fun t c => rule.readValue base table t c n)

private theorem runWork_eq (base : Option (Table S V)) (table : Table S V) (jobs : List (Work S)) :
    rule.runWork base table jobs = jobs.foldl (rule.perform base) table := by
  fun_induction runWork
  case case3 table s b n rest hit ih => cases n <;> simp [perform,fill,hit,ih]
  all_goals simp_all [fill, schedule, List.foldl_append, List.foldl_map, perform] <;> rfl

private def fillStack (base : Option (Table S V)) (s : S) (b n : Nat) (table : Table S V) :=
  rule.runWork base table [.visit s b n]

@[csimp] private theorem fill_eq : @fill = @fillStack := by
  funext S A inst hash menu V rule base s b n table
  rw [fillStack, runWork_eq]
  rfl

private theorem fill_accurate {base : Option (Table S V)}
    (valid : ∀ saved ∈ base, rule.Accurate saved) (s : S) (b n : Nat) (table : Table S V)
    (ok : rule.Accurate table) : rule.Accurate (rule.fill base s b n table) := by
  induction n generalizing s b table with
  | zero =>
    rw [fill]
    split
    · exact ok
    · exact ok.add s b 0
  | succ n ih =>
    rw [fill]
    split
    · exact ok
    split
    · exact ok.add s b (n+1)
    · rename_i miss
      have ready : rule.Accurate ((menu.children s b).foldl
          (fun acc k => rule.fill base k.1 k.2 n acc) table) :=
        List.foldlRecOn (motive := rule.Accurate) _ _ ok (fun acc valid k _ => ih k.1 k.2 acc valid)
      simp only [rule.readValue_eq valid ready,← rule.step_eq s b n miss]
      exact ready.add s b (n+1)

/-- Return a lookup function and the number of stored decisions. Queries outside
the prepared branches use the direct rule. -/
def prepare (s : S) (b n : Nat) : (S → Nat → Nat → V) × Nat :=
  let table := rule.fill none s b n ∅
  (rule.lookup table, table.size)

theorem prepare_eq (s : S) (b n : Nat) :
    (rule.prepare s b n).1 = rule.direct :=
  rule.lookup_eq (rule.fill_accurate (base := none) (by simp) s b n ∅ (by simp [Accurate]))

private def fillMany (requests : List (S × Nat × Nat)) : Table S V :=
  requests.foldl (fun acc (s,b,n) => rule.fill none s b n acc) ∅

private theorem fillMany_accurate (requests : List (S × Nat × Nat)) :
    rule.Accurate (rule.fillMany requests) :=
  List.foldlRecOn (motive := rule.Accurate) _ _ (by simp [Accurate])
    (fun acc ok k _ => rule.fill_accurate (base := none) (by simp) k.1 k.2.1 k.2.2 acc ok)

/-- Prepare several (state, balance, remaining attempts) requests in a single
table. Shared descendants and repeated requests reuse the stored decisions. -/
def prepareMany (requests : List (S × Nat × Nat)) : (S → Nat → Nat → V) × Nat :=
  let table := rule.fillMany requests
  (rule.lookup table, table.size)

theorem prepareMany_eq (requests : List (S × Nat × Nat)) :
    (rule.prepareMany requests).1 = rule.direct :=
  rule.lookup_eq (rule.fillMany_accurate requests)

theorem prepareMany_singleton (s : S) (b n : Nat) :
    rule.prepareMany [(s,b,n)] = rule.prepare s b n := rfl

-- Build the temporary table once before the rule asks for child values.
private def branchTable (saved : Table S V) (children : List (S × Nat)) (n : Nat) : Table S V :=
  children.foldl (fun acc k => rule.fill (some saved) k.1 k.2 n acc) ∅

private theorem branchTable_eq (saved : Table S V) (ok : rule.Accurate saved)
    (children : List (S × Nat)) (n : Nat) :
    rule.readValue (some saved) (rule.branchTable saved children n) = rule.direct := by
  have valid : ∀ table ∈ some saved, rule.Accurate table := by simpa
  apply rule.readValue_eq valid
  exact List.foldlRecOn (motive := rule.Accurate) _ _ (by simp [Accurate])
    (fun acc h k _ => rule.fill_accurate valid k.1 k.2 n acc h)

-- Keep one pending step per single-successor decision. Unwind with a left
-- fold so even a long chain needs no nested calls or temporary hash table.
private def unwind (pending : List (V → V)) (value : V) :=
  pending.foldl (fun v f => f v) value

private def resumeStep (s : S) (b n : Nat) (child : S × Nat) (value : V) :=
  rule.step s b n fun t c =>
    if t = child.1 ∧ c = child.2 then value else rule.direct t c n

omit [Hashable S] in
private theorem resumeStep_eq (s : S) (b n : Nat) (child : S × Nat) (miss : ¬menu.goal s) :
    rule.resumeStep s b n child (rule.direct child.1 child.2 n) = rule.direct s b (n+1) := by
  rw [resumeStep, rule.step_eq s b n miss]
  congr 1
  funext t c
  split
  · rename_i eq
    rw [eq.1, eq.2]
  · rfl

private def follow (table : Table S V) (pending : List (V → V)) (s : S) (b : Nat) :
    Nat → V
  | 0 => unwind pending (rule.lookup table s b 0)
  | n+1 =>
    match table[(s,b,n+1)]? with
    | some value => unwind pending value
    | none =>
      if menu.goal s then unwind pending (rule.direct s b (n+1))
      else match menu.children s b with
        | [] => unwind pending (rule.step s b n fun t c => rule.direct t c n)
        | k :: ks =>
          if ks.all (· == k) then
            follow table (rule.resumeStep s b n k :: pending) k.1 k.2 n
          else
            let ready := rule.branchTable table (k :: ks) n
            unwind pending (rule.step s b n fun t c => rule.readValue (some table) ready t c n)

private theorem follow_eq (table : Table S V) (ok : rule.Accurate table)
    (pending : List (V → V)) (s : S) (b n : Nat) :
    rule.follow table pending s b n = unwind pending (rule.direct s b n) := by
  induction n generalizing pending s b with
  | zero => rw [follow, rule.lookup_eq ok]
  | succ n ih =>
    rw [follow]
    split
    · rename_i value hit
      rw [ok _ _ _ _ hit]
    · split
      · rfl
      · rename_i miss
        split
        · rw [rule.step_eq s b n miss]
        · split
          · rw [ih, unwind, List.foldl_cons, rule.resumeStep_eq _ _ _ _ miss]
            rfl
          · simp only [rule.branchTable_eq table ok, rule.step_eq s b n miss]

private def query (table : Table S V) (_ : rule.Accurate table) :=
  rule.follow table []

private def onDemand (table : Table S V) (_ : rule.Accurate table) := rule.lookup table

@[csimp] private theorem onDemand_eq : @onDemand = @query := by
  funext S A inst hash menu V rule table ok s b n
  rw [onDemand, rule.lookup_eq ok, query, rule.follow_eq table ok]
  rfl

/-- Prepare the requested branches. Outside queries follow single successors
and reuse prepared decisions after forks. Only missing branch values go
into a temporary table. The retained count stays unchanged. -/
def prepareManyOnDemand (requests : List (S × Nat × Nat)) : (S → Nat → Nat → V) × Nat :=
  let table := rule.fillMany requests
  (rule.onDemand table (rule.fillMany_accurate requests), table.size)

/-- Prepare one root. Outside queries reuse prepared decisions across branches. -/
def prepareOnDemand (s : S) (b n : Nat) : (S → Nat → Nat → V) × Nat :=
  rule.prepareManyOnDemand [(s,b,n)]

theorem prepareManyOnDemand_eq (requests : List (S × Nat × Nat)) :
    rule.prepareManyOnDemand requests = rule.prepareMany requests := rfl

theorem prepareOnDemand_eq (s : S) (b n : Nat) :
    rule.prepareOnDemand s b n = rule.prepare s b n := rfl

private theorem fill_keeps (s : S) (b n : Nat) (table : Table S V)
    (k : S × Nat × Nat) (old : table.contains k) : (rule.fill none s b n table).contains k := by
  induction n generalizing s b table with
  | zero => rw [fill]; split <;> simp [Std.HashMap.contains_insert,old]
  | succ n ih =>
    rw [fill]
    split
    · exact old
    split
    · simp [Std.HashMap.contains_insert,old]
    · rw [Std.HashMap.contains_insert,Bool.or_eq_true]
      right
      exact List.foldlRecOn (motive := fun t : Table S V => t.contains k = true) _ _ old
        (fun acc h x _ => ih x.1 x.2 acc h)

private theorem fill_self (s : S) (b n : Nat) (table : Table S V) :
    (rule.fill none s b n table).contains (s,b,n) := by
  cases n with
  | zero => rw [fill]; split <;> simp_all [known,Std.HashMap.contains_insert]
  | succ n =>
    rw [fill]
    split
    · assumption
    split <;> simp [Std.HashMap.contains_insert]

private theorem filled (requests : List (S × Nat × Nat)) (k : S × Nat × Nat)
    (mem : k ∈ requests) (table : Table S V) :
    (requests.foldl (fun acc (s,b,n) => rule.fill none s b n acc) table).contains k := by
  induction requests generalizing table with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨s,b,n⟩ := x
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · exact List.foldlRecOn (motive := fun t : Table S V => t.contains (s,b,n) = true)
        _ _ (rule.fill_self s b n table) (fun acc h y _ => rule.fill_keeps _ _ _ acc _ h)
    · exact ih h _

/-- Repeating an earlier request changes neither the lookup nor the table size,
even when more requests follow. -/
theorem prepareMany_repeat (before after : List (S × Nat × Nat)) (k : S × Nat × Nat)
    (mem : k ∈ before) :
    rule.prepareMany (before ++ k :: after) = rule.prepareMany (before ++ after) := by
  obtain ⟨s,b,n⟩ := k
  have hit := rule.filled before (s,b,n) mem ∅
  simp only [prepareMany,fillMany,List.foldl_append,List.foldl_cons]
  cases n <;> rw [fill,known,ite_eq_left hit]

/-- Return the value for each request in order and the number of distinct cache entries. -/
def evaluateMany (requests : List (S × Nat × Nat)) : List V × Nat :=
  let (lookup,count) := rule.prepareMany requests
  (requests.map (fun (s,b,n) => lookup s b n),count)

theorem evaluateMany_eq (requests : List (S × Nat × Nat)) :
    (rule.evaluateMany requests).1 = requests.map (fun (s,b,n) => rule.direct s b n) := by
  simp only [evaluateMany,prepareMany_eq]

end Recurrence

/-- Recurrence for maximizing success probability, preserving menu order on ties. -/
def successRule : Recurrence menu (PolicyValue A) where
  direct := menu.best
  step s b _ next := menu.bestStep s b fun t c => (next t c).value
  step_eq s b n miss := menu.best_step s b n miss

/-- The initial decision and an executable policy sharing the computed decisions.
The count includes terminal and zero-attempt states. -/
structure Solution (S A : Type) where
  first : PolicyValue A
  policy : AttemptPolicy S
  count : Nat

/-- Cache by state, balance and remaining attempts. A query outside the prepared
branches shares the stored decisions without changing the retained count. -/
def solve (s : S) (budget limit : Nat) : Solution S A :=
  let (decideAt,count) := menu.successRule.prepareOnDemand s budget limit
  ⟨decideAt s budget limit,
    ⟨menu.goal,fun t b n => (decideAt t b n).choice.map (menu.draw t)⟩,count⟩

theorem solve_spec (s : S) (budget limit : Nat) :
    (menu.solve s budget limit).first = menu.best s budget limit ∧
    (menu.solve s budget limit).policy = menu.policy := by
  simp only [solve,Recurrence.prepareOnDemand_eq,Recurrence.prepare_eq]
  exact ⟨rfl,rfl⟩

/-- Compare a cached optimal decision with a probability target. Skip the
decision tree when the target alone determines the answer. -/
def reachesCached (s : S) (budget limit : Nat) (target : Rat) : Bool :=
  if target ≤ 0 then true else if 1 < target then false
  else decide (target ≤ (menu.solve s budget limit).first.value)

theorem reachesCached_eq (s : S) (budget limit : Nat) (target : Rat) :
    menu.reachesCached s budget limit target = menu.reaches s budget limit target := by
  rw [reachesCached,reaches,(menu.solve_spec s budget limit).1]

/-- Compare initial decisions for several requests. Preserve input order and
multiplicity in the answers and count distinct entries in the shared table. -/
def solveMany (requests : List (S × Nat × Nat)) : List (PolicyValue A) × Nat :=
  menu.successRule.evaluateMany requests

theorem solveMany_eq (requests : List (S × Nat × Nat)) :
    (menu.solveMany requests).1 = requests.map (fun (s,b,n) => menu.best s b n) := by
  exact menu.successRule.evaluateMany_eq requests

theorem solveMany_singleton (s : S) (b n : Nat) :
    menu.solveMany [(s,b,n)] = ([(menu.solve s b n).first],(menu.solve s b n).count) := rfl

end Gamelib.AttemptMenu
