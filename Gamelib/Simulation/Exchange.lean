import Gamelib.Core.Resources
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

/-- Minimum initial stock for each kind. Earlier outputs can pay later costs. -/
def required : List (Exchange K) → Stock K
  | [] => fun _ => 0
  | e::es => fun k => amount e.costs k + (required es k - amount e.outputs k)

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

private def countPaid (done : Nat) (s : Stock K) : List (Exchange K) → Nat
  | [] => done
  | e :: es =>
    match e.settleCached s with
    | none => done
    | some next => countPaid (done+1) next es

/-- Number of exchanges paid before the first shortfall. -/
def affordablePrefix (s : Stock K) (es : List (Exchange K)) : Nat :=
  countPaid 0 s es

private theorem countPaid_iff (done : Nat) (s : Stock K) (es : List (Exchange K)) (n : Nat) :
    done + n ≤ countPaid done s es ↔ n ≤ es.length ∧ (run s (es.take n)).isSome := by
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

structure Submission (Player Choice : Type) where
  sender : Player
  round : Nat
  choice : Choice

namespace Submission
variable {P C : Type} [DecidableEq P]

def ofOrder (turn : Nat) (x : P × C) : Submission P C := ⟨x.1,turn,x.2⟩

private def select (turn : Nat) (received : List (Submission P C)) (p : P) :
    Option (P × C) := do
  let cmd ← received.find? fun r => r.sender == p && r.round == turn
  return (p,cmd.choice)

private theorem selected (turn : Nat) (received : List (Submission P C))
    (players : List P) (orders : List (P × C)) :
    players.mapM (select turn received) = some orders ↔
      orders.map Prod.fst = players ∧ ∀ x ∈ orders,
        received.find? (fun r => r.sender == x.1 && r.round == turn) = some (ofOrder turn x) := by
  induction players generalizing orders with
  | nil => cases orders <;> simp
  | cons p ps ih =>
    cases found : received.find? (fun r => r.sender == p && r.round == turn) with
    | none =>
      cases orders with
      | nil => simp [List.mapM_cons,select,found]
      | cons x xs =>
        simp [List.mapM_cons,select,found]
        grind
    | some cmd =>
      obtain ⟨sender,round,choice⟩ := cmd
      have matchKey := List.find?_some found
      simp at matchKey
      obtain ⟨rfl,rfl⟩ := matchKey
      cases orders with
      | nil => simp [List.mapM_cons,select,found,Option.bind_eq_some_iff]
      | cons x xs =>
        simp [List.mapM_cons,select,found,Option.bind_eq_some_iff,ih,ofOrder]
        grind

omit [DecidableEq P] in
private theorem perm_of_orders {orders : List (P × C)} {turn : Nat}
    {received : List (Submission P C)} (nd : (orders.map Prod.fst).Nodup)
    (len : received.length = orders.length)
    (mem : ∀ x ∈ orders, ofOrder turn x ∈ received) :
    (orders.map (ofOrder turn)).Perm received := by
  induction orders generalizing received with
  | nil => simp at len; simp [len]
  | cons x xs ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (mem x (by simp))
    simp only [List.map_cons,List.nodup_cons] at nd
    simp at len
    rw [List.map_cons]
    refine (List.Perm.cons _ (ih nd.2 (received := a ++ b) (by simp; omega) ?_)).trans
      List.perm_middle.symm
    intro y hy
    have different : ofOrder turn y ≠ ofOrder turn x := by
      intro eq
      exact nd.1 (List.mem_map.mpr ⟨_,hy,congrArg sender eq⟩)
    simpa [different] using mem y (by simp [hy])

private theorem retrieve {received : List (Submission P C)} (turn : Nat) (x : P × C)
    (nd : (received.map sender).Nodup) (mem : ofOrder turn x ∈ received) :
    received.find? (fun r => r.sender == x.1 && r.round == turn) = some (ofOrder turn x) := by
  induction received with
  | nil => contradiction
  | cons r rs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with eq | tail
    · subst r
      simp [ofOrder]
    · have ne : r.sender ≠ x.1 := fun e => nd.1 (List.mem_map.mpr ⟨_,tail,e.symm⟩)
      simp [ne,ih nd.2 tail]

end Submission

/-- Accept exactly one current submission per participant in roster order. -/
def collectRound {P C : Type} [DecidableEq P] (players : List P) (turn : Nat)
    (received : List (Submission P C)) : Option (List (P × C)) :=
  if !players.isEmpty && players.Nodup && received.length == players.length then
    players.mapM (Submission.select turn received)
  else none

/-- The validated roster determines the order. Reconstructing the original
submissions from the result preserves every packet, including its turn. -/
theorem collectRound_iff {P C : Type} [DecidableEq P] (players : List P) (turn : Nat)
    (received : List (Submission P C)) (orders : List (P × C)) :
    collectRound players turn received = some orders ↔
      players ≠ [] ∧ players.Nodup ∧ orders.map Prod.fst = players ∧
      (orders.map (Submission.ofOrder turn)).Perm received := by
  unfold collectRound
  have aux (b : Bool) (x : Option (List (P × C))) :
      (if b then x else none) = some orders ↔ b ∧ x = some orders := by cases b <;> simp
  rw [aux,Submission.selected]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq,
    show players.isEmpty = false ↔ players ≠ [] by simp]
  constructor
  · rintro ⟨⟨⟨ne,nd⟩,len⟩,ord,found⟩
    refine ⟨ne,nd,ord,Submission.perm_of_orders (ord ▸ nd) ?_ ?_⟩
    · simpa [← ord] using len
    · exact fun x hx => List.mem_of_find?_eq_some (found x hx)
  · rintro ⟨ne,nd,ord,perm⟩
    have len := perm.length_eq
    have unique := (perm.map Submission.sender).nodup_iff
    simp [Function.comp_def,Submission.ofOrder,ord] at unique
    refine ⟨⟨⟨ne,nd⟩,by simpa [← ord] using len.symm⟩,ord,fun x hx => ?_⟩
    exact Submission.retrieve _ _ (unique.mp nd) (perm.subset (List.mem_map_of_mem hx))

theorem collectRound_perm {P C : Type} [DecidableEq P] (players : List P) (turn : Nat)
    {xs ys : List (Submission P C)} (perm : xs.Perm ys) :
    collectRound players turn xs = collectRound players turn ys := by
  apply Option.ext
  intro orders
  rw [collectRound_iff,collectRound_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.trans perm,fun h => h.trans perm.symm⟩

end Gamelib
