import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Stock

/-! Settle ordered exchanges and calculate stock requirements and shortfalls. -/

namespace Gamelib

/-- Costs must be affordable before outputs are credited. -/
structure Exchange (Kind : Type) where
  costs : List (Kind × Nat)
  outputs : List (Kind × Nat)
  deriving DecidableEq, Repr

namespace Exchange
variable {K : Type} [DecidableEq K]

def amount (entries : List (K × Nat)) (k : K) : Nat :=
  ((entries.filter (fun e => e.1 == k)).map Prod.snd).sum

-- Sum matching rows in one pass without allocating a filtered list.
private def amountTR (entries : @& List (K × Nat)) (k : K) : Nat :=
  entries.foldl (fun acc e => if e.1 == k then acc + e.2 else acc) 0

@[csimp] private theorem amount_eq : @amount = @amountTR := by
  funext K inst entries k
  have loop (acc : Nat) :
      entries.foldl (fun acc e => if e.1 == k then acc + e.2 else acc) acc =
        acc + amount entries k := by
    induction entries generalizing acc with
    | nil => simp [amount]
    | cons e es ih =>
      rw [List.foldl_cons, ih]
      by_cases h : e.1 = k <;> simp [amount,h,Nat.add_assoc]
  simpa [amountTR] using (loop 0).symm

-- Stop at the first failed debit. Previously checked kinds need no second scan.
private def paidKinds (enough : K → Bool) (seen : List K) : List (K × Nat) → Option (List K)
  | [] => some seen
  | (k,_) :: rest =>
    if k ∈ seen then paidKinds enough seen rest
    else if enough k then paidKinds enough (k :: seen) rest
    else none

/-- Compare the combined costs of each kind with the opening stock.
An exchange cannot pay its own costs with its outputs. -/
def canPay (costs : List (K × Nat)) (s : Stock K) : Bool :=
  (paidKinds (fun k => amount costs k ≤ s k) [] costs).isSome

theorem canPay_eq (costs : List (K × Nat)) (s : Stock K) :
    canPay costs s = costs.all (fun x => amount costs x.1 ≤ s x.1) := by
  have loop (enough : K → Bool) (xs : List (K × Nat)) (seen : List K)
      (ok : ∀ k ∈ seen, enough k) :
      (paidKinds enough seen xs).isSome = xs.all (fun x => enough x.1) := by
    induction xs generalizing seen with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨k,n⟩ := x
      by_cases known : k ∈ seen
      · simp [paidKinds, known, ok k known, ih seen ok]
      · cases h : enough k with
        | false => simp [paidKinds, known, h]
        | true =>
          have next : ∀ j ∈ k :: seen, enough j := List.forall_mem_cons.mpr ⟨h,ok⟩
          simp [paidKinds, known, h, ih _ next]
  exact loop (fun k => amount costs k ≤ s k) costs [] (by simp)

def settle (e : Exchange K) (s : Stock K) : Option (Stock K) :=
  if e.costs.all (fun x => amount e.costs x.1 ≤ s x.1)
  then some (fun k => s k - amount e.costs k + amount e.outputs k)
  else none

theorem affordable_iff (e : Exchange K) (s : Stock K) :
    e.costs.all (fun x => amount e.costs x.1 ≤ s x.1) ↔ ∀ k, amount e.costs k ≤ s k := by
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro affordable k
    by_cases present : ∃ x ∈ e.costs, x.1 = k
    · obtain ⟨x,hx,rfl⟩ := present
      exact affordable x hx
    · have empty : e.costs.filter (fun x => x.1 == k) = [] := by
        simp [List.filter_eq_nil_iff] at *
        rintro _ b hb rfl
        exact present b hb
      simp [amount,empty]
  · exact fun h x _ => h x.1

theorem canPay_iff (costs : List (K × Nat)) (s : Stock K) :
    canPay costs s ↔ sufficient s (amount costs) := by
  rw [canPay_eq]
  exact (Exchange.mk costs []).affordable_iff s

private def settleOnce (e : Exchange K) (s : Stock K) : Option (Stock K) :=
  if canPay e.costs s then some (fun k => s k - amount e.costs k + amount e.outputs k)
  else none

@[csimp] private theorem settle_eq : @settle = @settleOnce := by
  funext K inst e s
  simp only [settle, settleOnce, canPay_eq]

theorem balance (e : Exchange K) (s out : Stock K) (h : e.settle s = some out) (k : K) :
    out k + amount e.costs k = s k + amount e.outputs k := by
  unfold settle at h
  split at h
  · rename_i affordable
    have enough := (e.affordable_iff s).mp affordable k
    cases Option.some.inj h
    dsimp
    omega
  · contradiction

/-- Debit the sender before crediting the same quantity to the recipient.
A self-transfer still requires the sender to hold the items. -/
def transfer {I : Type} (sender recipient : I) (item : K) (quantity : Nat) :
    Exchange (I × K) :=
  ⟨[((sender,item),quantity)],[((recipient,item),quantity)]⟩

theorem transfer_settle {I : Type} [DecidableEq I] (sender recipient : I)
    (item : K) (quantity : Nat) (s : Stock (I × K)) :
    (transfer sender recipient item quantity).settle s =
      if quantity ≤ s (sender,item) then
        some (fun key => s key - (if (sender,item) = key then quantity else 0) +
          (if (recipient,item) = key then quantity else 0))
      else none := by
  simp [transfer,settle,amount]
  split
  · congr 1
    funext key
    by_cases a : (sender,item) = key <;> by_cases b : (recipient,item) = key <;>
      simp [a,b]
  · rfl

/-- Run the exchanges in order. Each step must be affordable before crediting its outputs. -/
def run (s : Stock K) : List (Exchange K) → Option (Stock K)
  | [] => some s
  | e::es => (e.settle s).bind fun next => run next es

-- Unread kinds require no arithmetic. Keep earlier exchanges in order so a
-- later lookup can fold over them without a call stack of stock functions.
private def deferred (base : Stock K) (paid : Array (Exchange K)) : Stock K := fun k =>
  paid.foldl (fun n e => n - amount e.costs k + amount e.outputs k) (base k)

private def runFrom (base : Stock K) (paid : Array (Exchange K)) :
    List (Exchange K) → Option (Stock K)
  | [] => some (deferred base paid)
  | e :: es =>
    if canPay e.costs (deferred base paid) then runFrom base (paid.push e) es
    else none

private theorem runFrom_eq (base : Stock K) (paid : Array (Exchange K)) (es : List (Exchange K)) :
    runFrom base paid es = run (deferred base paid) es := by
  induction es generalizing paid with
  | nil => rfl
  | cons e es ih =>
    rw [runFrom,run,settle,← canPay_eq]
    split
    · rw [ih,Option.bind_some]
      congr 1
      funext k
      exact Array.foldl_push
    · rfl

private def runDeferred (base : Stock K) (es : List (Exchange K)) := runFrom base #[] es

@[csimp] private theorem run_eq_deferred : @run = @runDeferred := by
  funext K inst base es
  have empty : deferred base #[] = base := by funext k; simp [deferred]
  rw [runDeferred,runFrom_eq,empty]

/-- Minimum initial stock for each kind. Earlier outputs can pay later costs. -/
def required : List (Exchange K) → Stock K
  | [] => fun _ => 0
  | e::es => fun k => amount e.costs k + (required es k - amount e.outputs k)

-- Fold the amounts for the requested kind, avoiding a chain of deferred stock lookups.
private def requiredTR (es : List (Exchange K)) : Stock K := fun k =>
  es.foldr (fun e n => amount e.costs k + (n - amount e.outputs k)) 0

@[csimp] private theorem required_eq : @required = @requiredTR := by
  funext K inst es k
  unfold requiredTR
  induction es with
  | nil => rfl
  | cons e es ih => simp only [required, List.foldr_cons, ih]

theorem run_iff (s : Stock K) (es : List (Exchange K)) :
    (run s es).isSome ↔ sufficient s (required es) := by
  induction es generalizing s with
  | nil => simp [run,sufficient,required]
  | cons e es ih =>
    rw [run,settle]
    split
    · rename_i paid
      rw [Option.bind_some,ih]
      unfold sufficient
      apply forall_congr'
      intro k
      have := (e.affordable_iff s).mp paid k
      simp only [required]
      omega
    · rename_i no
      rw [e.affordable_iff] at no
      simp only [Option.bind_none,Option.isSome_none,Bool.false_eq_true,false_iff]
      exact fun h => no fun k => Nat.le_trans (Nat.le_add_right _ _) (h k)

-- Evaluate the changed balances now. Repeated charges for the same kind
-- can read the previous result without replaying earlier settlements.
private def cachedStock (saved : List (K × Nat)) (s : Stock K) : Stock K :=
  fun k => match saved.lookup k with
    | some value => value
    | none => s k

private theorem cacheBalances_eq (keys : List K) (s : Stock K) :
    cachedStock (keys.map fun k => (k,s k)) s = s := by
  funext k
  unfold cachedStock
  split
  · rename_i v eq
    obtain ⟨left,right,parts,_⟩ := List.lookup_eq_some_iff.mp eq
    have member : (k,v) ∈ keys.map (fun x => (x,s x)) := by rw [parts]; simp
    obtain ⟨x,_,same⟩ := List.mem_map.mp member
    cases same
    rfl
  · rfl

/-- Cache the changed balances for repeated reads in a long sequence. -/
def settleCached (e : Exchange K) (s : Stock K) : Option (Stock K) :=
  match e.settle s with
  | none => none
  | some next =>
    let keys := (e.costs ++ e.outputs).map Prod.fst
    let saved := keys.map fun k => (k,next k)
    some (cachedStock saved next)

theorem settleCached_eq (e : Exchange K) (s : Stock K) : e.settleCached s = e.settle s := by
  cases h : e.settle s <;> simp only [settleCached,h,cacheBalances_eq]

-- Extend the paid kinds with any kinds appearing only in the outputs.
private def addOutputs (seen : List K) (outputs : List (K × Nat)) :=
  outputs.foldl (fun ks x => if x.1 ∈ ks then ks else x.1 :: ks) seen

private def settleCachedTR (e : Exchange K) (s : Stock K) : Option (Stock K) := do
  let paid ← paidKinds (fun k => amount e.costs k ≤ s k) [] e.costs
  let next := fun k => s k - amount e.costs k + amount e.outputs k
  let keys := (addOutputs paid e.outputs).reverse
  return cachedStock (keys.map fun k => (k,next k)) next

@[csimp] private theorem settleCached_fast : @settleCached = @settleCachedTR := by
  funext K inst e s
  rw [settleCached_eq]
  unfold settleCachedTR settle
  rw [← canPay_eq, canPay]
  cases paidKinds (fun k => decide (amount e.costs k ≤ s k)) [] e.costs <;>
    simp [-List.map_reverse, cacheBalances_eq]

private def countPaid (done : Nat) (s : Stock K) : List (Exchange K) → Nat × Option (Stock K)
  | [] => (done,some s)
  | e :: es =>
    match e.settleCached s with
    | none => (done,none)
    | some next => countPaid (done+1) next es

namespace Internal

/-- Read the most recent balances, falling back directly to the opening stock. -/
def read (base : Stock K) (saved : List (K × Nat)) := cachedStock saved base

private theorem lookup_erase (k j : K) (ne : j ≠ k) (saved : List (K × Nat)) :
    (saved.eraseP (fun p => k == p.1)).lookup j = saved.lookup j := by
  induction saved with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i,n⟩ := p
    by_cases h : k = i
    · subst i
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
    · simp [List.lookup_cons,h,ih]

-- Move the changed kind to the front and drop its previous balance.
private def applyRows (op : Nat → Nat → Nat) (base : Stock K) (saved : List (K × Nat)) :
    List (K × Nat) → List (K × Nat)
  | [] => saved
  | (k,n) :: rows =>
    let next := (k, op (read base saved k) n) :: saved.eraseP (fun p => k == p.1)
    applyRows op base next rows

private theorem applyRows_eq (op : Nat → Nat → Nat) (zero : ∀ n, op n 0 = n)
    (add : ∀ n a b, op (op n a) b = op n (a+b))
    (base : Stock K) (saved rows : List (K × Nat)) (j : K) :
    read base (applyRows op base saved rows) j = op (read base saved j) (amount rows j) := by
  induction rows generalizing saved with
  | nil => simp [applyRows,amount,zero]
  | cons p rows ih =>
    obtain ⟨k,n⟩ := p
    rw [applyRows,ih]
    by_cases h : j = k
    · subst j
      simp [read,cachedStock,amount,add]
    · simp [read,cachedStock,amount,List.lookup_cons,beq_eq_false_iff_ne.mpr h,Ne.symm h,lookup_erase k j h]

/-- Apply a paid exchange to a flat list of balances. Each kind touched by a
recent transaction stays near the front, independent of the history length. -/
def applyPaid (base : Stock K) (saved : List (K × Nat)) (e : Exchange K) :=
  applyRows Nat.add base (applyRows Nat.sub base saved e.costs) e.outputs

theorem applyPaid_eq (base : Stock K) (saved : List (K × Nat)) (e : Exchange K)
    (paid : canPay e.costs (read base saved)) :
    e.settleCached (read base saved) = some (read base (applyPaid base saved e)) := by
  rw [settleCached_eq,settle,← canPay_eq,ite_eq_left paid]
  congr 1
  funext j
  unfold applyPaid
  rw [applyRows_eq Nat.add Nat.add_zero Nat.add_assoc,applyRows_eq Nat.sub Nat.sub_zero Nat.sub_sub]
  rfl

end Internal

private def countFrom (base : Stock K) (done : Nat) (saved : List (K × Nat)) :
    List (Exchange K) → Nat × Option (Stock K)
  | [] => (done,some (Internal.read base saved))
  | e :: es =>
    if canPay e.costs (Internal.read base saved) then
      countFrom base (done+1) (Internal.applyPaid base saved e) es
    else (done,none)

private theorem countFrom_eq (base : Stock K) (done : Nat) (saved : List (K × Nat))
    (es : List (Exchange K)) :
    countFrom base done saved es = countPaid done (Internal.read base saved) es := by
  induction es generalizing done saved with
  | nil => rfl
  | cons e es ih =>
    rw [countFrom,countPaid]
    split
    · rename_i paid
      rw [Internal.applyPaid_eq _ _ e paid]
      exact ih _ _
    · rename_i unpaid
      simp [settleCached_eq,settle,← canPay_eq,unpaid]

private def countFlat (done : Nat) (s : Stock K) (es : List (Exchange K)) :=
  countFrom s done [] es

@[csimp] private theorem countPaid_eq : @countPaid = @countFlat := by
  funext K inst done s es
  exact (countFrom_eq s done [] es).symm

/-- Number of exchanges paid before the first shortfall. -/
def affordablePrefix (s : Stock K) (es : List (Exchange K)) : Nat :=
  (countPaid 0 s es).1

private theorem countPaid_iff (done : Nat) (s : Stock K) (es : List (Exchange K)) (n : Nat) :
    done + n ≤ (countPaid done s es).1 ↔ n ≤ es.length ∧ (run s (es.take n)).isSome := by
  induction es generalizing done s n with
  | nil => simp [countPaid,run]; omega
  | cons e es ih =>
    rw [countPaid,settleCached_eq]
    cases h : e.settle s with
    | none => cases n <;> simp [run,h] <;> omega
    | some next =>
      cases n with
      | zero =>
        have paid := (ih (done+1) next 0).mpr (by simp [run])
        simp [run]
        omega
      | succ n =>
        rw [show done + (n+1) = done+1+n by omega,ih]
        simp [run,h]

theorem affordablePrefix_iff (s : Stock K) (es : List (Exchange K)) (n : Nat) :
    n ≤ affordablePrefix s es ↔ n ≤ es.length ∧ sufficient s (required (es.take n)) := by
  simpa only [affordablePrefix,Nat.zero_add,run_iff] using countPaid_iff 0 s es n

/-- Settle in order, returning the final stock or the zero-based index of
the first unpaid exchange. Cache balances for the kinds touched at each step. -/
def runChecked (stock : Stock K) (es : List (Exchange K)) : Except Nat (Stock K) :=
  let (paid, out) := countPaid 0 stock es
  match out with
  | some final => .ok final
  | none => .error paid

private theorem countPaid_succ (done : Nat) (s : Stock K) (es : List (Exchange K)) :
    countPaid (done+1) s es = ((countPaid done s es).1 + 1, (countPaid done s es).2) := by
  induction es generalizing done s with
  | nil => rfl
  | cons e es ih =>
    simp only [countPaid]
    cases e.settleCached s with
    | none => rfl
    | some next => exact ih (done+1) next

/-- The head exchange fails at index zero. A paid head shifts later failures by one. -/
theorem runChecked_cons (s : Stock K) (e : Exchange K) (es : List (Exchange K)) :
    runChecked s (e :: es) = match e.settle s with
      | none => .error 0
      | some next => (runChecked next es).mapError Nat.succ := by
  unfold runChecked
  rw [countPaid,settleCached_eq]
  cases e.settle s with
  | none => rfl
  | some next =>
    simp only [countPaid_succ 0]
    generalize countPaid 0 next es = result
    obtain ⟨i,_|out⟩ := result <;> rfl

/-- Report the first failing index in the combined list, even when paying in batches. -/
theorem runChecked_append (s : Stock K) (xs ys : List (Exchange K)) :
    runChecked s (xs ++ ys) = (runChecked s xs).bind fun next =>
      (runChecked next ys).mapError (xs.length + ·) := by
  induction xs generalizing s with
  | nil =>
    change runChecked s ys = (runChecked s ys).mapError (0 + ·)
    cases runChecked s ys <;> simp [Except.mapError]
  | cons e xs ih =>
    rw [List.cons_append, runChecked_cons, runChecked_cons]
    cases e.settle s with
    | none => rfl
    | some next =>
      simp only [ih, List.length_cons]
      cases runChecked next xs with
      | error => rfl
      | ok mid =>
        simp only [Except.bind, Except.mapError]
        cases runChecked mid ys <;> simp <;> omega

private theorem countPaid_run (done : Nat) (s : Stock K) (es : List (Exchange K)) :
    (countPaid done s es).2 = run s es := by
  induction es generalizing done s with
  | nil => rfl
  | cons e es ih =>
    rw [countPaid,settleCached_eq,run]
    cases e.settle s with
    | none => rfl
    | some next => exact ih (done+1) next

/-- A checked run returns the same stock as ordinary settlement. On failure,
the number of paid exchanges is the index of the first unpaid exchange. -/
theorem runChecked_eq (stock : Stock K) (es : List (Exchange K)) :
    runChecked stock es = match run stock es with
      | some out => .ok out
      | none => .error (affordablePrefix stock es) := by
  rw [← countPaid_run 0 stock es]
  unfold runChecked affordablePrefix
  generalize countPaid 0 stock es = result
  obtain ⟨n,_|out⟩ := result <;> rfl

theorem runChecked_toOption (stock : Stock K) (es : List (Exchange K)) :
    (runChecked stock es).toOption = run stock es := by
  rw [runChecked_eq]
  cases run stock es <;> rfl

theorem runChecked_error {stock : Stock K} {failed : Nat} {es : List (Exchange K)}
    (bad : runChecked stock es = .error failed) :
    failed < es.length ∧ (run stock (es.take failed)).isSome ∧
      run stock (es.take (failed+1)) = none := by
  rw [runChecked_eq] at bad
  cases unpaid : run stock es with
  | some out => simp [unpaid] at bad
  | none =>
    simp [unpaid] at bad
    have spec (n : Nat) : n ≤ failed ↔ n ≤ es.length ∧ (run stock (es.take n)).isSome := by
      rw [← bad, affordablePrefix_iff, run_iff]
    obtain ⟨le, ok⟩ := (spec failed).mp (Nat.le_refl _)
    have lt : failed < es.length := by
      apply Nat.lt_of_le_of_ne le
      intro eq
      simp [eq, unpaid] at ok
    refine ⟨lt, ok, ?_⟩
    have last := mt (spec (failed+1)).mpr (Nat.not_succ_le_self _)
    simpa [show failed + 1 ≤ es.length from lt] using last

theorem run_append (s : Stock K) (xs ys : List (Exchange K)) :
    run s (xs ++ ys) = (run s xs).bind (fun next => run next ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases step : x.settle s <;> simp [run,step,ih]

/-- Extra stock survives the same exchanges unchanged. -/
theorem run_add {s out : Stock K} {es : List (Exchange K)} (h : run s es = some out)
    (extra : Stock K) :
    run (fun k => s k + extra k) es = some (fun k => out k + extra k) := by
  induction es generalizing s with
  | nil => simp [run] at h; subst out; rfl
  | cons e es ih =>
    rw [run,settle] at h ⊢
    split at h
    · rename_i paid
      rw [ite_eq_left ((e.affordable_iff _).mpr (fun k =>
        Nat.le_trans ((e.affordable_iff s).mp paid k) (Nat.le_add_right _ _))),Option.bind_some]
      rw [Option.bind_some] at h
      have eq : (fun k => s k + extra k - amount e.costs k + amount e.outputs k) =
          (fun k => s k - amount e.costs k + amount e.outputs k + extra k) := by
        funext k
        have := (e.affordable_iff s).mp paid k
        omega
      rw [eq]
      exact ih h
    · contradiction

/-- All kinds mentioned by costs or outputs, including zero entries. -/
def kinds (rules : List (Exchange K)) :=
  (rules.flatMap fun e => (e.costs ++ e.outputs).map Prod.fst).eraseDups

theorem amount_absent {entries : List (K × Nat)} {k : K}
    (h : ∀ x ∈ entries, x.1 ≠ k) : amount entries k = 0 := by
  have empty : entries.filter (fun x => x.1 == k) = [] :=
    List.filter_eq_nil_iff.mpr (by simpa using h)
  simp [amount,empty]

/-- Missing units in first cost order. Combine repeated costs before comparing
them with stock. Outputs cannot fund the same exchange. -/
def shortfalls (e : Exchange K) (s : Stock K) : List (K × Nat) :=
  let keys := (e.costs.map Prod.fst).eraseDups
  (keys.filter fun k => s k < amount e.costs k).map fun k => (k, amount e.costs k - s k)

theorem mem_shortfalls (e : Exchange K) (s : Stock K) (k : K) (n : Nat) :
    (k,n) ∈ e.shortfalls s ↔ 0 < n ∧ s k + n = amount e.costs k := by
  simp only [shortfalls,List.mem_map,List.mem_filter,List.mem_eraseDups,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨_,lt⟩,rfl,rfl⟩
    omega
  · intro h
    refine ⟨k,⟨?_,by omega⟩,rfl,by omega⟩
    apply Classical.byContradiction
    intro absent
    simp only [not_exists,not_and] at absent
    have := amount_absent absent
    omega

theorem shortfalls_nodup (e : Exchange K) (s : Stock K) :
    ((e.shortfalls s).map Prod.fst).Nodup := by
  simp only [shortfalls,List.map_map,Function.comp_def,List.map_id_fun']
  exact List.Nodup.sublist List.filter_sublist (eraseDups_nodup _)

theorem shortfalls_nil_iff (e : Exchange K) (s : Stock K) :
    e.shortfalls s = [] ↔ ∃ out, e.settle s = some out := by
  have eq : e.shortfalls s = [] ↔ ∀ k, amount e.costs k ≤ s k := by
    constructor
    · intro empty k
      by_cases le : amount e.costs k ≤ s k
      · exact le
      have mem := (e.mem_shortfalls s k (amount e.costs k - s k)).mpr (by omega)
      simp [empty] at mem
    · intro enough
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨k,n⟩ mem
      have := (e.mem_shortfalls s k n).mp mem
      specialize enough k
      omega
  rw [eq,← e.affordable_iff s]
  unfold settle
  split <;> simp_all <;> assumption

theorem unchanged {s out : Stock K} {steps : List (Exchange K)} {k : K}
    (h : run s steps = some out) (outside : k ∉ kinds steps) : out k = s k := by
  induction steps generalizing s with
  | nil => simp [run] at h; rw [h]
  | cons e es ih =>
    cases first : e.settle s with
    | none => simp [run,first] at h
    | some next =>
      simp [run,first] at h
      simp only [kinds,List.flatMap_cons,List.mem_eraseDups,List.mem_append,
        List.mem_map,not_or] at outside
      have c : amount e.costs k = 0 :=
        amount_absent fun x hx eq => outside.1 ⟨x,.inl hx,eq⟩
      have o : amount e.outputs k = 0 :=
        amount_absent fun x hx eq => outside.1 ⟨x,.inr hx,eq⟩
      rw [ih h (by simpa only [kinds,List.mem_eraseDups] using outside.2)]
      simpa [c,o] using e.balance _ _ first k

end Exchange

end Gamelib
