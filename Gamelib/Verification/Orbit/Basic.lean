import Std.Data.HashMap

/-! Detect the first repeated state or stop and query the resulting timeline. -/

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

/-- Once a transition fails, every later tick retains the same reason. -/
theorem after_error {n : Nat} {e : R} (h : after next start n = .error e)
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

/-- The array holds the first `i` states in execution order. -/
def Cached (states : Array S) (i : Nat) : Prop :=
  states.size = i ∧ ∀ n, n < i → ∃ s, states[n]? = some s ∧ after next start n = .ok s

private theorem Cached.get {states : Array S} {i n : Nat}
    (h : Cached next start states i) (lt : n < states.size) :
    after next start n = .ok states[n] := by
  obtain ⟨t,m,eq⟩ := h.2 n (h.1 ▸ lt)
  rw [Array.getElem?_eq_getElem lt] at m
  rw [Option.some.inj m,eq]

/-- The scan result and every stored state agree with direct execution. -/
def Consistent (limit : Nat) (tab : Table S R) :=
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

theorem prepare_spec (limit : Nat) :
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

end Gamelib.Orbit
