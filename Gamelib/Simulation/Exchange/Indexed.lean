import Gamelib.Simulation.Exchange.Basic
import Std.Data.HashMap.Lemmas

/-! Settle exchanges row by row with a hash map of balances. -/

namespace Gamelib.Exchange

/-- Current quantities for resource kinds touched by settlement. -/
abbrev Balances (K : Type) [DecidableEq K] [Hashable K] := Std.HashMap K Nat

variable {K : Type} [DecidableEq K] [Hashable K]

/-- Use the opening stock only for kinds absent from the index. -/
@[inline] def readStock (base : Stock K) (balances : Balances K) : Stock K := fun k =>
  match balances[k]? with
  | some value => value
  | none => base k

@[simp] theorem readStock_empty (base : Stock K) : readStock base ∅ = base := by
  funext k
  simp [readStock]

private def creditRows (base : Stock K) (balances : Balances K) : List (K × Nat) → Balances K
  | [] => balances
  | (k,n) :: rest =>
    creditRows base (balances.insert k (readStock base balances k + n)) rest

private def payRows (base : Stock K) (outputs : List (K × Nat)) (balances : Balances K) :
    List (K × Nat) → Option (Balances K)
  | [] => some (creditRows base balances outputs)
  | (k,n) :: rest =>
    let available := readStock base balances k
    if n ≤ available then payRows base outputs (balances.insert k (available - n)) rest
    else none

/-- Debit costs in order and credit outputs only after all debits succeed.
Return no balances on a shortfall. Keep the same base when reusing the index. -/
def settleInto (e : Exchange K) (base : Stock K) (balances : Balances K) : Option (Balances K) :=
  payRows base e.outputs balances e.costs

private theorem read_insert (base : Stock K) (balances : Balances K) (k j : K) (n : Nat) :
    readStock base (balances.insert k n) j =
      if k = j then n else readStock base balances j := by
  by_cases h : k = j <;> simp [readStock,Std.HashMap.getElem?_insert,h]

omit [Hashable K] in
private theorem amount_cons_row (k j : K) (n : Nat) (rest : List (K × Nat)) :
    amount ((k,n) :: rest) j = (if k = j then n else 0) + amount rest j := by
  by_cases h : k = j <;> simp [amount,h]

private theorem creditRows_eq (base : Stock K) (balances : Balances K)
    (outputs : List (K × Nat)) (j : K) :
    readStock base (creditRows base balances outputs) j =
      readStock base balances j + amount outputs j := by
  induction outputs generalizing balances with
  | nil => simp [creditRows,amount]
  | cons row rest ih =>
    obtain ⟨k,n⟩ := row
    rw [creditRows,ih,read_insert,amount_cons_row]
    by_cases h : k = j <;> simp [h,Nat.add_assoc]

/-- Reading the updated index gives exactly the stock from ordinary settlement,
including for repeated rows and a nonempty opening index. -/
theorem settleInto_eq (e : Exchange K) (base : Stock K) (balances : Balances K) :
    (e.settleInto base balances).map (readStock base) = e.settle (readStock base balances) := by
  classical
  obtain ⟨costs,outputs⟩ := e
  unfold settleInto settle
  have check (xs : List (K × Nat)) (s : Stock K) :
      xs.all (fun x => amount xs x.1 ≤ s x.1) ↔ ∀ j, amount xs j ≤ s j :=
    (Exchange.mk xs outputs).affordable_iff s
  simp only [check]
  induction costs generalizing balances with
  | nil =>
    simp only [payRows,Option.map_some]
    rw [ite_eq_left (by intro j; simp [amount])]
    congr 1
    funext j
    simp [creditRows_eq,amount]
  | cons row rest ih =>
    obtain ⟨k,n⟩ := row
    rw [payRows]
    by_cases h : n ≤ readStock base balances k
    · rw [ite_eq_left h,ih]
      have paid : (∀ j, amount rest j ≤
            readStock base (balances.insert k (readStock base balances k - n)) j) ↔
          ∀ j, amount ((k,n) :: rest) j ≤ readStock base balances j := by
        apply forall_congr'
        intro j
        rw [read_insert,amount_cons_row]
        by_cases hj : k = j
        · subst j
          simp only [ite_true]
          omega
        · simp [hj]
      simp only [paid]
      split
      · congr 1
        funext j
        rw [read_insert,amount_cons_row]
        by_cases hj : k = j <;> simp [hj,Nat.sub_sub]
      · rfl
    · rw [ite_eq_right h,Option.map_none,ite_eq_right]
      intro paid
      specialize paid k
      rw [amount_cons_row,ite_eq_left rfl] at paid
      omega

/-- Settle a single exchange with a fresh index. For a sequence, reuse the
balances returned by `settleInto` with the same opening stock. -/
def settleIndexed (e : Exchange K) (base : Stock K) : Option (Stock K) :=
  (e.settleInto base ∅).map (readStock base)

theorem settleIndexed_eq (e : Exchange K) (base : Stock K) :
    e.settleIndexed base = e.settle base := by
  rw [settleIndexed,settleInto_eq,readStock_empty]

/-- Sum repeated inventory rows into a reusable balance map. A kind present
only in zero rows has an explicit zero balance. Read missing kinds as zero
with `readStock (fun _ => 0)`. -/
def indexAmounts (items : List (K × Nat)) : Balances K :=
  creditRows (fun _ => 0) ∅ items

theorem readStock_indexAmounts (items : List (K × Nat)) :
    readStock (fun _ => 0) (indexAmounts items) = amount items := by
  funext k
  simp [indexAmounts,creditRows_eq]

end Gamelib.Exchange
