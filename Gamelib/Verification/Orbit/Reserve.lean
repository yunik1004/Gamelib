import Gamelib.Verification.Orbit.Totals

/-! Determine the minimum opening stock or certify a recurring loss. -/

namespace Gamelib.Orbit

variable {S R : Type} (next : S → Except R S) (start : S)
  [DecidableEq S] [Hashable S] (value : S → Int)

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

/-- Compare opening stock with a precomputed reserve. A cutoff leaves the answer
unknown only if the stock covers every observed tick. -/
def Reserve.canFund? (reserve : Reserve) (stock : Nat) : Option Bool :=
  match reserve with
  | .sufficient amount => some (decide (amount ≤ stock))
  | .draining .. => some false
  | .cutoff amount => if amount ≤ stock then none else some false

/-- A positive answer covers every tick. A negative answer guarantees a deficit.
An inconclusive scan certifies nonnegative balances through the cutoff. -/
theorem canFund_spec (limit stock : Nat) :
    match ((prepare next start limit).totals value).reserve.canFund? stock with
    | some true => (∀ s, scan next start limit ≠ .cutoff s) ∧
        ∀ n, 0 ≤ (stock : Int) + total next start value n
    | some false => ∃ n, (stock : Int) + total next start value n < 0
    | none => (∃ s, scan next start limit = .cutoff s) ∧
        ∀ n, n ≤ limit → 0 ≤ (stock : Int) + total next start value n := by
  have spec := reserve_spec next start value limit
  generalize r : ((prepare next start limit).totals value).reserve = res at spec ⊢
  cases res with
  | sufficient amount =>
    by_cases enough : amount ≤ stock
    · simp only [Reserve.canFund?,decide_eq_true enough]
      refine ⟨?_,(spec stock).mp enough⟩
      intro s hit
      have h : ((prepare next start limit).totals value).result = .cutoff s := hit
      simp [Totals.reserve,h] at r
    · simp only [Reserve.canFund?,decide_eq_false enough]
      exact Classical.byContradiction fun no =>
        enough ((spec stock).mpr fun n => Int.not_lt.mp fun neg => no ⟨n,neg⟩)
  | draining loss period => exact spec.2 stock
  | cutoff amount =>
    simp only [Reserve.canFund?]
    by_cases enough : amount ≤ stock
    · rw [ite_eq_left enough]
      exact ⟨spec.1,(spec.2 stock).mp enough⟩
    · rw [ite_eq_right enough]
      exact Classical.byContradiction fun no =>
        enough ((spec.2 stock).mpr fun n _ => Int.not_lt.mp fun neg => no ⟨n,neg⟩)

theorem canFund_eq_none_iff (limit stock : Nat) :
    ((prepare next start limit).totals value).reserve.canFund? stock = none ↔
      (∃ s, scan next start limit = .cutoff s) ∧
      ∀ n, n ≤ limit → 0 ≤ (stock : Int) + total next start value n := by
  constructor
  · intro h
    have spec := canFund_spec next start value limit stock
    rw [h] at spec
    exact spec
  · rintro ⟨⟨s,hit⟩,safe⟩
    have spec := reserve_spec next start value limit
    have h : ((prepare next start limit).totals value).result = .cutoff s := hit
    simp only [Totals.reserve,h] at spec ⊢
    simp [Reserve.canFund?,(spec.2 stock).mpr safe]

end Gamelib.Orbit
