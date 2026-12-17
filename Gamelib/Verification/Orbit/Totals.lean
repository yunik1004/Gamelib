import Gamelib.Verification.Orbit.Basic

/-! Accumulate signed changes over a deterministic timeline. -/

namespace Gamelib.Orbit

variable {S R : Type} (next : S → Except R S) (start : S)
  [DecidableEq S] [Hashable S] (value : S → Int)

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
theorem sums_eq {tab : Table S R} {k : Nat} (c : Cached next start tab.states k)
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

/-- Advancing by whole periods from any cycle phase adds a fixed amount per period. -/
theorem phase_total {limit i j : Nat} {s : S} (hit : scan next start limit = .cycle i j s)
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

/-- Reduce a cumulative total to a stored phase and a count of completed periods. -/
theorem total_cycle {limit i j : Nat} {s : S}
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

end Gamelib.Orbit
