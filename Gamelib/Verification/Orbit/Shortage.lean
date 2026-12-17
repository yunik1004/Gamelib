import Gamelib.Verification.Orbit.Totals

/-! Find the first negative balance, including deficits beyond the first cycle. -/

namespace Gamelib.Orbit

variable {S R : Type} (next : S → Except R S) (start : S)
  [DecidableEq S] [Hashable S] (value : S → Int)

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

/-- A cutoff is inconclusive exactly when no observed balance is negative. -/
theorem firstShortage_cutoff_iff (limit stock : Nat) :
    ((prepare next start limit).totals value).firstShortage stock = .cutoff ↔
      (∃ s, scan next start limit = .cutoff s) ∧
      ∀ n, n ≤ limit → 0 ≤ (stock : Int) + total next start value n := by
  constructor
  · intro h
    have spec := firstShortage_spec next start value limit stock
    rw [h] at spec
    exact ⟨spec.1,fun n le => Int.not_lt.mp (spec.2 n le)⟩
  · rintro ⟨⟨s,hit⟩,safe⟩
    let tab := prepare next start limit
    obtain ⟨spec,cache⟩ := prepare_spec next start limit
    have eq : (prepare next start limit).result = .cutoff s := hit
    rw [eq] at spec cache
    have empty : (tab.totals value).observed stock = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro n mem
      obtain ⟨le,bad⟩ := (observed_iff next start value (tab := tab) cache ⟨s,spec.1⟩ stock n).mp mem
      exact (Int.not_lt.mpr (safe n le)) bad
    have result : (tab.totals value).result = .cutoff s := hit
    change (tab.totals value).firstShortage stock = _
    simp [Totals.firstShortage,result,empty,earliest]

end Gamelib.Orbit
