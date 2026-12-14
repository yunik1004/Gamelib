import Std.Data.HashMap

namespace Gamelib.Orbit

/-- A stop is observed on the next attempted transition. A cycle needs no
extra transition once the same state has been reached twice. -/
inductive Result (S R : Type) where
  | stopped (index : Nat) (state : S) (reason : R)
  | cycle (first again : Nat) (state : S)
  | cutoff (state : S)
  deriving Repr, DecidableEq

variable {S R : Type} (next : S → Except R S) (start : S)

/-- A stop reason persists after the first failed transition. -/
def after : Nat → Except R S
  | 0 => .ok start
  | n+1 => match after n with
    | .ok s => next s
    | .error e => .error e

private theorem after_error {n : Nat} {e : R} (h : after next start n = .error e)
    (m : Nat) (le : n ≤ m) : after next start m = .error e := by
  obtain ⟨k,rfl⟩ := Nat.le.dest le
  clear le
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc,after,ih]

def DistinctBefore (n : Nat) : Prop :=
  ∀ i j, i < n → j < n → ∀ s, after next start i = .ok s → after next start j = .ok s → i = j

def Spec (limit : Nat) : Result S R → Prop
  | .stopped i s e => i < limit ∧ after next start i = .ok s ∧ next s = .error e ∧
      DistinctBefore next start (i+1)
  | .cycle i j s => i < j ∧ j ≤ limit ∧ after next start i = .ok s ∧
      after next start j = .ok s ∧ DistinctBefore next start j
  | .cutoff s => after next start limit = .ok s ∧ DistinctBefore next start (limit+1)

/-- Distinct states before the scan result. The result holds the final observation. -/
structure Table (S R : Type) where
  states : Array S
  result : Result S R
  deriving Repr

/-- An unknown tick is strictly beyond a cutoff. A known stop persists. -/
def Table.get? (tab : Table S R) (n : Nat) : Option (Except R S) :=
  if h : n < tab.states.size then some (.ok tab.states[n])
  else match tab.result with
    | .cutoff s => if n == tab.states.size then some (.ok s) else none
    | .stopped i s e => if n == i then some (.ok s) else some (.error e)
    | .cycle i j _ => tab.states[i + (n-i) % (j-i)]?.map Except.ok

private def Cached (states : Array S) (i : Nat) : Prop :=
  states.size = i ∧ ∀ n, n < i → ∃ s, states[n]? = some s ∧ after next start n = .ok s

private theorem Cached.get {states : Array S} {i n : Nat}
    (h : Cached next start states i) (lt : n < states.size) :
    after next start n = .ok states[n] := by
  obtain ⟨t,m,eq⟩ := h.2 n (h.1 ▸ lt)
  rw [Array.getElem?_eq_getElem lt] at m
  rw [Option.some.inj m,eq]

private def Consistent (limit : Nat) (tab : Table S R) :=
  Spec next start limit tab.result ∧ Cached next start tab.states
    (match tab.result with
     | .stopped i _ _ => i
     | .cycle _ j _ => j
     | .cutoff _ => limit)

private theorem push {states : Array S} {i : Nat} {s : S}
    (h : Cached next start states i) (here : after next start i = .ok s) :
    Cached next start (states.push s) (i+1) := by
  refine ⟨by simp [h.1],?_⟩
  intro n lt
  rw [Array.getElem?_push,h.1]
  split
  · subst n; exact ⟨s,rfl,here⟩
  exact h.2 n (by omega)

variable [DecidableEq S] [Hashable S]

private def visit (seen : Std.HashMap S Nat) (states : Array S)
    (i : Nat) (s : S) (fuel : Nat) : Table S R :=
  match seen[s]? with
  | some j => ⟨states,.cycle j i s⟩
  | none =>
    match fuel with
    | 0 => ⟨states,.cutoff s⟩
    | k+1 =>
      match next s with
      | .error e => ⟨states,.stopped i s e⟩
      | .ok t => visit (seen.insert s i) (states.push s) (i+1) t k

/-- Scan once and retain the states for later queries. -/
def prepare (limit : Nat) := visit next ∅ #[] 0 start limit

/-- Attempt at most limit transitions, retaining the first index of each state. -/
def scan (limit : Nat) := (prepare next start limit).result

private def Indexed (seen : Std.HashMap S Nat) (i : Nat) :=
  ∀ s j, seen[s]? = some j ↔ j < i ∧ after next start j = .ok s

private theorem distinct {seen : Std.HashMap S Nat} {i : Nat}
    (h : Indexed next start seen i) : DistinctBefore next start i := by
  intro a b ha hb s x y
  exact Option.some.inj (((h s a).mpr ⟨ha,x⟩).symm.trans ((h s b).mpr ⟨hb,y⟩))

private theorem extend {seen : Std.HashMap S Nat} {i : Nat} {s : S}
    (h : Indexed next start seen i) (here : after next start i = .ok s) (fresh : seen[s]? = none) :
    Indexed next start (seen.insert s i) (i+1) := by
  intro t j
  rw [Std.HashMap.getElem?_insert]
  by_cases eq : s = t
  · subst t
    simp only [beq_self_eq_true,ite_true,Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨by omega,here⟩
    · rintro ⟨lt,hit⟩
      by_cases old : j < i
      · have := (h s j).mpr ⟨old,hit⟩
        simp [fresh] at this
      omega
  · simp [eq,h t j]
    grind

private theorem visit_spec (fuel i : Nat) (s : S) (seen : Std.HashMap S Nat)
    (here : after next start i = .ok s) (h : Indexed next start seen i)
    (states : Array S) (cache : Cached next start states i) :
    Consistent next start (i+fuel) (visit next seen states i s fuel) := by
  rw [visit.eq_def]
  cases found : seen[s]? with
  | some j =>
    obtain ⟨lt,atJ⟩ := (h s j).mp found
    exact ⟨⟨lt,by omega,atJ,here,distinct next start h⟩,cache⟩
  | none =>
    have more := extend next start h here found
    cases fuel with
    | zero => exact ⟨⟨here,distinct next start more⟩,cache⟩
    | succ k =>
      cases result : next s with
      | error e => exact ⟨⟨by omega,here,result,distinct next start more⟩,cache⟩
      | ok t =>
        rw [show i + (k+1) = i+1+k by omega]
        exact visit_spec k _ _ _ (by rw [after,here]; exact result) more _ (push next start cache here)

private theorem prepare_spec (limit : Nat) :
    Consistent next start limit (prepare next start limit) := by
  simpa [prepare] using visit_spec next start limit 0 start ∅ rfl (by simp [Indexed])
    #[] (by simp [Cached])

theorem scan_spec (limit : Nat) : Spec next start limit (scan next start limit) := by
  exact (prepare_spec next start limit).1

/-- The state at any offset repeats, including the first state of the cycle. -/
theorem periodic {limit i j : Nat} {s : S} (hit : scan next start limit = .cycle i j s)
    (offset : Nat) : after next start (i+offset) = after next start (j+offset) := by
  have h := scan_spec next start limit
  rw [hit] at h
  induction offset with
  | zero => exact h.2.2.1.trans h.2.2.2.1.symm
  | succ k ih => rw [← Nat.add_assoc,← Nat.add_assoc j,after,after,ih]

/-- A cycle rules out every stop reason, even beyond the search horizon. -/
theorem forever {limit i j : Nat} {s : S} (hit : scan next start limit = .cycle i j s)
    (n : Nat) : ∃ t, after next start n = .ok t := by
  have h := scan_spec next start limit
  rw [hit] at h
  have lt := h.1
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases early : n ≤ j
    · cases res : after next start n with
      | ok t => exact ⟨t,rfl⟩
      | error e =>
        have bad := after_error next start res j early
        rw [h.2.2.2.1] at bad
        contradiction
    · obtain ⟨t,eq⟩ := ih (i+(n-j)) (by omega)
      rw [periodic next start hit,show j + (n-j) = n by omega] at eq
      exact ⟨t,eq⟩

private theorem reduce_cycle {limit i j : Nat} {s : S} (hit : scan next start limit = .cycle i j s)
    (n : Nat) (le : i ≤ n) :
    after next start (i + (n-i) % (j-i)) = after next start n := by
  have spec := scan_spec next start limit
  rw [hit] at spec
  have lt := spec.1
  let d := j-i
  let a := (n-i) % d
  have repeatAt (k : Nat) :
      after next start (i+a) = after next start (i+(a+d*k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      rw [Nat.mul_succ]
      have eq : i + (a + (d*k+d)) = j + (a + d*k) := by unfold d; omega
      rw [eq]
      exact periodic next start hit _
  have eq : i + (a + d*((n-i)/d)) = n := by
    unfold a
    rw [Nat.mod_add_div]
    omega
  simpa only [eq] using repeatAt ((n-i)/d)

/-- A prepared lookup agrees with stepping from the start. Only a cutoff
leaves later states unknown. -/
theorem get?_spec (limit n : Nat) :
    (prepare next start limit).get? n =
      match scan next start limit with
      | .cutoff _ => if n ≤ limit then some (after next start n) else none
      | _ => some (after next start n) := by
  obtain ⟨spec,cache⟩ := prepare_spec next start limit
  unfold Table.get? scan
  cases hit : (prepare next start limit).result with
  | cutoff s =>
    rw [hit] at spec cache
    dsimp only [Spec] at spec cache
    have size := cache.1
    split
    · rename_i lt
      simp [show n ≤ limit by omega,Cached.get next start cache lt]
    · by_cases eq : n = limit
      · simp [eq,cache.1,spec.1]
      simp [cache.1,eq,show ¬n ≤ limit by omega]
  | stopped i s e =>
    rw [hit] at spec cache
    dsimp only [Spec] at spec cache
    have size := cache.1
    split
    · rename_i lt
      rw [Cached.get next start cache lt]
    · by_cases eq : n = i
      · simp [eq,spec.2.1]
      have stop : after next start (i+1) = .error e := by
        rw [after,spec.2.1]
        exact spec.2.2.1
      have past := after_error next start stop n (by omega)
      simp [eq,past]
  | cycle i j s =>
    rw [hit] at spec cache
    dsimp only [Spec] at spec cache
    have size := cache.1
    split
    · rename_i lt
      rw [Cached.get next start cache lt]
    · have lt := spec.1
      have bound := Nat.mod_lt (n-i) (show 0 < j-i by omega)
      obtain ⟨t,m,eq⟩ := cache.2 (i + (n-i) % (j-i)) (by omega)
      rw [reduce_cycle next start (limit := limit) hit n (by omega)] at eq
      simp [eq,m]

section Totals
variable (value : S → Int)

/-- Cumulative change for the first n transitions. Only successful steps contribute. -/
def total : Nat → Int
  | 0 => 0
  | n+1 => total n + match after next start n, after next start (n+1) with
    | .ok s, .ok _ => value s
    | _, _ => 0

/-- Prefix totals include zero and the total after the last accepted step. -/
structure Totals (S R : Type) where
  sums : Array Int
  result : Result S R
  deriving Repr

def Table.totals (tab : Table S R) (measure : S → Int) : Totals S R :=
  ⟨(tab.states.toList.scanl (fun x s => x + measure s) 0).toArray,tab.result⟩

/-- Reuse one period for all later queries. A stopped run keeps its final total. -/
def Totals.get? (t : Totals S R) (n : Nat) : Option Int :=
  match t.result with
  | .cutoff _ => t.sums[n]?
  | .stopped i _ _ => t.sums[min n i]?
  | .cycle i j _ =>
    if n < j then t.sums[n]? else do
      let first ← t.sums[i]?
      let last ← t.sums[j]?
      let part ← t.sums[i + (n-i) % (j-i)]?
      return part + Int.ofNat ((n-i) / (j-i)) * (last-first)

omit [DecidableEq S] [Hashable S] in
private theorem sums_eq {tab : Table S R} {k : Nat} (c : Cached next start tab.states k)
    (last : ∃ s, after next start k = .ok s) (n : Nat) (le : n ≤ k) :
    (tab.totals value).sums[n]? = some (total next start value n) := by
  simp only [Table.totals,List.getElem?_toArray]
  induction n with
  | zero =>
    cases tab.states.toList <;> simp [total]
  | succ n ih =>
    obtain ⟨s,mem,here⟩ := c.2 n le
    have live : ∃ t, after next start (n+1) = .ok t := by
      by_cases eq : n+1 = k
      · exact eq.symm ▸ last
      obtain ⟨t,_,h⟩ := c.2 (n+1) (by omega)
      exact ⟨t,h⟩
    obtain ⟨t,there⟩ := live
    rw [List.getElem?_succ_scanl,ih (by omega),Array.getElem?_toList,mem,total,here,there]
    rfl

/-- Every full period changes the total by the same signed amount. -/
theorem total_period {limit i j : Nat} {s : S}
    (hit : scan next start limit = .cycle i j s) (k : Nat) :
    total next start value (j+k) = total next start value (i+k) +
      (total next start value j - total next start value i) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc i,total,total,ih,
      periodic next start hit k,Nat.add_assoc i,periodic next start hit (k+1),Nat.add_assoc j]
    omega

private theorem phase_total {limit i j : Nat} {s : S} (hit : scan next start limit = .cycle i j s)
    (k : Nat) (lo : i ≤ k) (q : Nat) :
    total next start value (k+(j-i)*q) = total next start value k +
      (q : Int)*(total next start value j - total next start value i) := by
  have spec := scan_spec next start limit
  rw [hit] at spec
  have lt := spec.1
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,show k+((j-i)*q+(j-i)) = j+(k+(j-i)*q-i) by omega,
      total_period next start value hit,show i+(k+(j-i)*q-i) = k+(j-i)*q by omega,ih]
    rw [show (↑(q+1) : Int) = ↑q + 1 by omega,Int.add_mul,Int.one_mul]
    omega

private theorem total_cycle {limit i j : Nat} {s : S}
    (hit : scan next start limit = .cycle i j s) (n : Nat) (le : j ≤ n) :
    total next start value n =
      total next start value (i + (n-i) % (j-i)) +
      Int.ofNat ((n-i) / (j-i)) * (total next start value j - total next start value i) := by
  have h := scan_spec next start limit
  rw [hit] at h
  have lt := h.1
  let d := j-i
  let a := (n-i) % d
  have repeatAt := phase_total next start value hit (i+a) (Nat.le_add_right _ _) ((n-i)/d)
  rw [Nat.add_assoc i a] at repeatAt
  have eq : i + (a + d*((n-i)/d)) = n := by
    unfold a
    rw [Nat.mod_add_div]
    omega
  rw [show i + (a + (j-i)*((n-i)/d)) = n from eq] at repeatAt
  exact repeatAt

/-- Each known total equals the sum over direct execution, including all full cycles. -/
theorem totals_spec (limit n : Nat) :
    ((prepare next start limit).totals value).get? n =
      match scan next start limit with
      | .cutoff _ => if n ≤ limit then some (total next start value n) else none
      | _ => some (total next start value n) := by
  obtain ⟨spec,cache⟩ := prepare_spec next start limit
  let tab := prepare next start limit
  have result : (tab.totals value).result = scan next start limit := rfl
  change (tab.totals value).get? n = _
  rw [Totals.get?,result]
  change Spec next start limit (scan next start limit) at spec
  cases hit : scan next start limit with
  | cutoff s =>
    rw [hit] at spec
    unfold scan at hit
    rw [hit] at cache
    dsimp only [Spec] at spec cache
    by_cases le : n ≤ limit
    · rw [ite_eq_left le]
      exact sums_eq next start value cache ⟨s,spec.1⟩ n le
    · rw [ite_eq_right le]
      have len : (tab.totals value).sums.size = limit+1 := by
        simp [tab,Table.totals,cache.1]
      exact Array.getElem?_eq_none (by omega)
  | stopped i s e =>
    rw [hit] at spec
    unfold scan at hit
    rw [hit] at cache
    dsimp only [Spec] at spec cache
    have sum := sums_eq next start value (tab := tab) cache ⟨s,spec.2.1⟩ (min n i) (Nat.min_le_right _ _)
    by_cases le : n ≤ i
    · rw [Nat.min_eq_left le] at sum
      dsimp only
      rw [Nat.min_eq_left le]
      exact sum
    have stop : after next start (i+1) = .error e := by
      rw [after,spec.2.1]
      exact spec.2.2.1
    have frozen (k : Nat) : total next start value (i+k) = total next start value i := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← Nat.add_assoc,total,ih,after_error next start stop _ (show i+1 ≤ i+k+1 by omega)]
        cases after next start (i+k) <;> simp
    have eq := frozen (n-i)
    rw [show i+(n-i) = n by omega] at eq
    have eqMin : total next start value (min n i) = total next start value n := by
      rw [Nat.min_eq_right (by omega : i ≤ n),eq]
    exact sum.trans (congrArg some eqMin)
  | cycle i j s =>
    rw [hit] at spec
    have h := hit
    unfold scan at h
    rw [h] at cache
    dsimp only [Spec] at spec cache
    have sum := sums_eq next start value (tab := tab) cache ⟨s,spec.2.2.2.1⟩
    have lt := spec.1
    dsimp only
    split
    · exact sum n (by omega)
    · have bound := Nat.mod_lt (n-i) (show 0 < j-i by omega)
      rw [sum i (by omega),sum j (by omega),sum (i+(n-i)%(j-i)) (by omega),
        total_cycle next start value hit n (by omega)]
      rfl

/-- A cutoff only certifies the opening stock needed through the last observed tick. -/
inductive Reserve where
  | sufficient (opening : Nat)
  | draining (loss period : Nat)
  | cutoff (opening : Nat)
  deriving DecidableEq, Repr

private def Totals.opening (t : Totals S R) :=
  (-(t.sums.min?.getD 0)).toNat

/-- Include all intermediate dips, even during profitable cycles. -/
def Totals.reserve (t : Totals S R) : Reserve :=
  match t.result with
  | .cutoff _ => .cutoff t.opening
  | .stopped .. => .sufficient t.opening
  | .cycle i j _ =>
    let loss := t.sums[i]?.getD 0 - t.sums[j]?.getD 0
    if loss > 0 then .draining loss.toNat (j-i) else .sufficient t.opening

omit [DecidableEq S] [Hashable S] in
private theorem opening_iff {tab : Table S R} {k : Nat} (c : Cached next start tab.states k)
    (last : ∃ s, after next start k = .ok s) (stock : Nat) :
    (tab.totals value).opening ≤ stock ↔ ∀ n, n ≤ k → 0 ≤ (stock : Int) + total next start value n := by
  have sum := sums_eq next start value (tab := tab) c last
  have size : (tab.totals value).sums.size = k+1 := by simp [Table.totals,c.1]
  unfold Totals.opening
  cases h : (tab.totals value).sums.min? with
  | none =>
    rw [Array.min?_eq_none_iff.mp h] at size
    simp at size
  | some low =>
    obtain ⟨mem,minimum⟩ := Array.min?_eq_some_iff.mp h
    dsimp only [Option.getD]
    constructor
    · intro bound n le
      have := minimum _ (Array.mem_iff_getElem?.mpr ⟨n,sum n le⟩)
      omega
    · intro enough
      obtain ⟨n,m⟩ := Array.mem_iff_getElem?.mp mem
      have lt := (Array.getElem?_eq_some_iff.mp m).choose
      have le : n ≤ k := by omega
      rw [sum n le] at m
      have eq := Option.some.inj m
      have := enough n le
      omega

private theorem deficit {limit i j : Nat} {s : S}
    (hit : scan next start limit = .cycle i j s)
    (loss : total next start value j < total next start value i) (stock : Nat) :
    ∃ n, (stock : Int) + total next start value n < 0 := by
  have spec := scan_spec next start limit
  rw [hit] at spec
  have lt := spec.1
  have falls (k : Nat) :
      total next start value (i+(j-i)*k) ≤ total next start value i - (k : Int) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,show i+((j-i)*k+(j-i)) = j+(j-i)*k by omega,
        total_period next start value hit]
      omega
  let k := ((stock : Int) + total next start value i).toNat + 1
  refine ⟨i+(j-i)*k,?_⟩
  have := falls k
  unfold k at *
  omega

/-- A sufficient reserve is exact for the whole run. A deficit defeats every
finite stock. A partial scan gives an exact bound through the cutoff only. -/
theorem reserve_spec (limit : Nat) :
    match ((prepare next start limit).totals value).reserve with
    | .sufficient amount => ∀ stock : Nat, amount ≤ stock ↔
        ∀ n, 0 ≤ (stock : Int) + total next start value n
    | .draining loss period =>
        (∃ i j s, scan next start limit = .cycle i j s ∧ period = j-i ∧
          0 < loss ∧ (loss : Int) = total next start value i - total next start value j) ∧
        ∀ stock : Nat, ∃ n, (stock : Int) + total next start value n < 0
    | .cutoff amount => (∃ s, scan next start limit = .cutoff s) ∧
        ∀ stock : Nat, amount ≤ stock ↔
          ∀ n, n ≤ limit → 0 ≤ (stock : Int) + total next start value n := by
  obtain ⟨spec,cache⟩ := prepare_spec next start limit
  let tab := prepare next start limit
  have result : (tab.totals value).result = scan next start limit := rfl
  change Spec next start limit (scan next start limit) at spec
  rw [Totals.reserve,result]
  cases hit : scan next start limit with
  | cutoff s =>
    rw [hit] at spec
    have eq : tab.result = .cutoff s := hit
    unfold tab at eq
    rw [eq] at cache
    exact ⟨⟨s,rfl⟩,opening_iff next start value cache ⟨s,spec.1⟩⟩
  | stopped i s e =>
    rw [hit] at spec
    have eq : tab.result = .stopped i s e := hit
    unfold tab at eq
    rw [eq] at cache
    intro stock
    rw [opening_iff next start value cache ⟨s,spec.2.1⟩]
    refine ⟨fun enough n => ?_,fun ok n _ => ok n⟩
    have sum := totals_spec next start value limit n
    rw [hit,Totals.get?,result,hit] at sum
    have bound := Nat.min_le_right n i
    have known := sums_eq next start value (tab := tab) cache ⟨s,spec.2.1⟩ _ bound
    have same := Option.some.inj (sum.symm.trans known)
    rw [same]
    exact enough _ bound
  | cycle i j s =>
    rw [hit] at spec
    have eq : tab.result = .cycle i j s := hit
    unfold tab at eq
    rw [eq] at cache
    have lt := spec.1
    have last := spec.2.2.2.1
    have sum := sums_eq next start value (tab := tab) cache ⟨s,last⟩
    dsimp only
    rw [sum i (Nat.le_of_lt lt),sum j (Nat.le_refl _)]
    dsimp only [Option.getD]
    by_cases loss : total next start value i - total next start value j > 0
    · rw [ite_eq_left loss]
      exact ⟨⟨i,j,s,rfl,rfl,by omega,by omega⟩,deficit next start value hit (by omega)⟩
    rw [ite_eq_right loss]
    intro stock
    rw [opening_iff next start value cache ⟨s,last⟩]
    refine ⟨fun enough n => ?_,fun ok n _ => ok n⟩
    by_cases le : n ≤ j
    · exact enough n le
    rw [total_cycle next start value hit n (by omega)]
    have bound := Nat.mod_lt (n-i) (show 0 < j-i by omega)
    have safe := enough (i+(n-i)%(j-i)) (show i+(n-i)%(j-i) ≤ j by omega)
    have gain := Int.mul_nonneg (Int.natCast_nonneg ((n-i)/(j-i)))
      (show 0 ≤ total next start value j - total next start value i by omega)
    rw [← Int.add_assoc]
    exact Int.add_nonneg safe gain

inductive Shortage where
  | atTick (tick : Nat)
  | safe
  | cutoff
  deriving Repr, DecidableEq

private def Totals.balance (t : Totals S R) (stock k : Nat) :=
  (stock : Int) + t.sums[k]?.getD 0

private def Totals.observed (t : Totals S R) (stock : Nat) :=
  (List.range t.sums.size).filter fun k => t.balance stock k < 0

private def Totals.later (t : Totals S R) (stock i j : Nat) :=
  let loss := (t.sums[i]?.getD 0 - t.sums[j]?.getD 0).toNat
  if loss == 0 then [] else
    ((List.range j).filter fun k => i ≤ k).map fun k =>
      k + (j-i)*((t.balance stock k).toNat / loss + 1)

private def earliest (xs : List Nat) (fallback : Shortage) :=
  match xs.min? with
  | some n => Shortage.atTick n
  | none => fallback

/-- First tick with negative stock. For a losing cycle, jump directly to
the first deficit at each phase and take the earliest one. -/
def Totals.firstShortage (t : Totals S R) (stock : Nat) : Shortage :=
  let seen := t.observed stock
  match t.result with
  | .cutoff _ => earliest seen .cutoff
  | .stopped .. => earliest seen .safe
  | .cycle i j _ => earliest (seen ++ t.later stock i j) .safe

private theorem earliest_spec (xs : List Nat) (fallback : Shortage) (bad : Nat → Prop)
    (valid : ∀ n, fallback ≠ .atTick n)
    (sound : ∀ n ∈ xs, bad n) (covers : ∀ n, bad n → ∃ k ∈ xs, k ≤ n) :
    match earliest xs fallback with
    | .atTick n => bad n ∧ ∀ k, k < n → ¬bad k
    | other => other = fallback ∧ ∀ n, ¬bad n := by
  unfold earliest
  cases h : xs.min? with
  | some n =>
    obtain ⟨m,least⟩ := List.min?_eq_some_iff.mp h
    refine ⟨sound n m,?_⟩
    intro k lt hk
    obtain ⟨x,mem,le⟩ := covers k hk
    have := least x mem
    omega
  | none =>
    have no (n) : ¬bad n := by
      intro hn
      obtain ⟨x,mem,_⟩ := covers n hn
      simp [List.min?_eq_none_iff.mp h] at mem
    cases fallback <;> simp_all

private theorem loss_iff (b g : Int) (q : Nat) (neg : g < 0) (ok : 0 ≤ b) :
    b + (q : Int) * g < 0 ↔ b.toNat / (-g).toNat < q := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have eq : (↑(q * (-g).toNat) : Int) = -((q : Int)*g) := by
    rw [Int.natCast_mul,Int.ofNat_toNat,Int.max_eq_left (by omega),Int.mul_neg]
  omega

omit [DecidableEq S] [Hashable S] in
private theorem observed_iff {tab : Table S R} {k : Nat} (c : Cached next start tab.states k)
    (last : ∃ s, after next start k = .ok s) (stock n : Nat) :
    n ∈ (tab.totals value).observed stock ↔ n ≤ k ∧ (stock : Int) + total next start value n < 0 := by
  have size : (tab.totals value).sums.size = k+1 := by simp [Table.totals,c.1]
  simp only [Totals.observed,List.mem_filter,List.mem_range,decide_eq_true_eq,size,Nat.lt_succ_iff]
  by_cases le : n ≤ k
  · simp [Totals.balance,sums_eq next start value (tab := tab) c last n le,le]
  simp [le]

private theorem cycle_shortage {limit i j : Nat} {s : S} (hit : scan next start limit = .cycle i j s)
    (stock : Nat) :
    let t := (prepare next start limit).totals value
    let bad := fun n => (stock : Int) + total next start value n < 0
    match earliest (t.observed stock ++ t.later stock i j) .safe with
    | .atTick n => bad n ∧ ∀ k, k < n → ¬bad k
    | other => other = .safe ∧ ∀ n, ¬bad n := by
  let tab := prepare next start limit
  let t := tab.totals value
  let g := total next start value j - total next start value i
  let b := fun k => (stock : Int) + total next start value k
  let q := fun k => (b k).toNat / (-g).toNat + 1
  obtain ⟨spec,cache⟩ := prepare_spec next start limit
  have eq : (prepare next start limit).result = .cycle i j s := hit
  rw [eq] at spec cache
  dsimp only [Spec] at spec cache
  have lt := spec.1
  have last := spec.2.2.2.1
  have seen := observed_iff next start value (tab := tab) cache ⟨s,last⟩ stock
  have sum := sums_eq next start value (tab := tab) cache ⟨s,last⟩
  have later (n : Nat) : n ∈ t.later stock i j ↔
      g < 0 ∧ ∃ k, i ≤ k ∧ k < j ∧ k+(j-i)*q k = n := by
    unfold t Totals.later
    rw [sum i (by omega),sum j (by omega)]
    dsimp only [Option.getD]
    have diff : total next start value i - total next start value j = -g := by unfold g; omega
    rw [diff]
    split
    · rename_i zero
      simp at zero
      simp [show ¬g < 0 by omega]
    · rename_i pos
      simp at pos
      simp only [List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
      constructor
      · rintro ⟨k,⟨hi,lo⟩,rfl⟩
        refine ⟨by omega,k,lo,hi,?_⟩
        simp [q,b,Totals.balance,sum k (by omega)]
      · rintro ⟨_,k,lo,hi,rfl⟩
        exact ⟨k,⟨hi,lo⟩,by simp [q,b,Totals.balance,sum k (by omega)]⟩
  have phase (k : Nat) (lo : i ≤ k) (p : Nat) :
      b (k+(j-i)*p) = b k + (p : Int)*g := by
    unfold b g
    rw [phase_total next start value hit k lo,Int.add_assoc]
  apply earliest_spec _ _ (fun n => b n < 0) (by simp)
  · intro n mem
    rcases List.mem_append.mp mem with m | m
    · exact ((seen n).mp m).2
    obtain ⟨neg,k,lo,_,rfl⟩ := (later n).mp m
    rw [phase k lo]
    by_cases ok : 0 ≤ b k
    · exact (loss_iff _ _ _ neg ok).mpr (Nat.lt_succ_self _)
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (q k)) (Int.le_of_lt neg)
    omega
  · intro n bad
    by_cases le : n ≤ j
    · exact ⟨n,List.mem_append_left _ ((seen n).mpr ⟨le,bad⟩),Nat.le_refl _⟩
    let k := i+(n-i)%(j-i)
    let p := (n-i)/(j-i)
    have bound := Nat.mod_lt (n-i) (show 0 < j-i by omega)
    have lo : i ≤ k := by unfold k; omega
    have hi : k < j := by unfold k; omega
    have decomp : k+(j-i)*p = n := by
      unfold k p
      rw [Nat.add_assoc,Nat.mod_add_div]
      omega
    have low := phase k lo p
    rw [decomp] at low
    by_cases early : b k < 0
    · exact ⟨k,List.mem_append_left _ ((seen k).mpr ⟨by omega,early⟩),by omega⟩
    have neg : g < 0 := by
      apply Int.lt_of_not_ge
      intro h
      have := Int.mul_nonneg (Int.natCast_nonneg p) h
      omega
    have enough : q k ≤ p := (loss_iff _ _ _ neg (by omega : 0 ≤ b k)).mp (by omega)
    refine ⟨_,List.mem_append_right _ ((later _).mpr ⟨neg,k,lo,hi,rfl⟩),?_⟩
    have := Nat.mul_le_mul_left (j-i) enough
    omega

/-- The reported tick is the first negative balance. A cutoff rules out
shortages only through the supplied limit. -/
theorem firstShortage_spec (limit stock : Nat) :
    let bad := fun n => (stock : Int) + total next start value n < 0
    match ((prepare next start limit).totals value).firstShortage stock with
    | .atTick n => bad n ∧ ∀ k, k < n → ¬bad k
    | .safe => ∀ n, ¬bad n
    | .cutoff => (∃ s, scan next start limit = .cutoff s) ∧ ∀ n, n ≤ limit → ¬bad n := by
  let tab := prepare next start limit
  let t := tab.totals value
  let bad := fun n => (stock : Int) + total next start value n < 0
  have result : t.result = scan next start limit := rfl
  obtain ⟨spec,cache⟩ := prepare_spec next start limit
  dsimp only
  rw [Totals.firstShortage,result]
  cases hit : scan next start limit with
  | cycle i j s =>
    have proof := cycle_shortage next start value hit stock
    dsimp only at proof ⊢
    split at proof <;> simp_all
  | stopped i s e =>
    have eq : (prepare next start limit).result = .stopped i s e := hit
    rw [eq] at spec cache
    dsimp only [Spec] at spec cache
    have seen := observed_iff next start value (tab := tab) cache ⟨s,spec.2.1⟩ stock
    have covers (n : Nat) (neg : bad n) : ∃ k ∈ t.observed stock, k ≤ n := by
      have atN := totals_spec next start value limit n
      rw [hit,Totals.get?,result,hit] at atN
      have le := Nat.min_le_right n i
      have known := sums_eq next start value (tab := tab) cache ⟨s,spec.2.1⟩ _ le
      have same := Option.some.inj (atN.symm.trans known)
      exact ⟨min n i,(seen _).mpr ⟨le,by rw [← same]; exact neg⟩,Nat.min_le_left _ _⟩
    have proof := earliest_spec (t.observed stock) .safe bad (by simp)
      (fun n m => ((seen n).mp m).2) covers
    dsimp only
    cases h : earliest (t.observed stock) .safe <;> rw [h] at proof
    · exact proof
    · exact proof.2
    · cases proof.1
  | cutoff s =>
    have eq : (prepare next start limit).result = .cutoff s := hit
    rw [eq] at spec cache
    dsimp only [Spec] at spec cache
    have seen := observed_iff next start value (tab := tab) cache ⟨s,spec.1⟩ stock
    have proof := earliest_spec (t.observed stock) .cutoff (fun n => n ≤ limit ∧ bad n)
      (by simp) (fun n m => (seen n).mp m) (fun n m => ⟨n,(seen n).mpr m,Nat.le_refl _⟩)
    dsimp only
    cases h : earliest (t.observed stock) .cutoff <;> rw [h] at proof
    · obtain ⟨⟨le,neg⟩,first⟩ := proof
      exact ⟨neg,fun k lt b => first k lt ⟨by omega,b⟩⟩
    · cases proof.1
    · exact ⟨⟨s,rfl⟩,fun n le b => proof.2 n ⟨le,b⟩⟩

end Totals
end Gamelib.Orbit
