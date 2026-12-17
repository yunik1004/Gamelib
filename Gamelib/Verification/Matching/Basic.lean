import Gamelib.Core.IndexedSearch
import Gamelib.Core.Foundation.Types
import Gamelib.Core.Foundation.Sum
import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.Hashed

/-! Verify owner assignments and capacity certificates against the original choices. -/

namespace Gamelib

/-- One list of eligible bin indices per item and one inclusive count range per bin. -/
structure Matching where
  choices : List (List Nat)
  bounds : List (Interval Nat)

inductive MatchResult where
  | assigned (owners : List Nat)
  | shortage (bins : List Nat)
  | overload (bins : List Nat)
  | invalidInput
  | invalidCertificate
  deriving Repr, DecidableEq

namespace Matching
variable (m : Matching)

def valid := m.choices.all fun row => row.all (· < m.bounds.length)

def eligible : List (List Nat) → List Nat → Bool
  | [], [] => true
  | row::rows, x::xs => row.contains x && eligible rows xs
  | _, _ => false

def minimum (i : Nat) := (m.bounds[i]?.map Interval.first).getD 0
def maximum (i : Nat) := (m.bounds[i]?.map Interval.last).getD 0

def accepts (owners : List Nat) :=
  m.valid && eligible m.choices owners && (List.range m.bounds.length).all fun i =>
    m.minimum i ≤ owners.count i && owners.count i ≤ m.maximum i

theorem eligible_length {rows : List (List Nat)} {owners : List Nat} (h : eligible rows owners) :
    owners.length = rows.length := by
  induction rows generalizing owners with
  | nil => cases owners <;> simp_all [eligible]
  | cons row rows ih =>
    cases owners <;> simp [eligible] at h ⊢
    exact ih h.2

theorem eligible_at {rows : List (List Nat)} {owners : List Nat} (h : eligible rows owners)
    {i : Nat} {row : List Nat} (atRow : rows[i]? = some row) :
    ∃ b ∈ row, owners[i]? = some b := by
  induction rows generalizing i owners with
  | nil => simp at atRow
  | cons r rs ih =>
    cases owners with
    | nil => simp [eligible] at h
    | cons x xs =>
      simp [eligible] at h
      cases i with
      | zero =>
        simp at atRow
        exact ⟨x,atRow ▸ h.1,rfl⟩
      | succ i => exact ih h.2 atRow

theorem count_bounds {owners : List Nat} (h : m.accepts owners)
    {i : Nat} {bound : Interval Nat} (atBin : m.bounds[i]? = some bound) :
    bound.contains (owners.count i) := by
  have lt := (List.getElem?_eq_some_iff.mp atBin).choose
  simp [accepts] at h
  simpa [Interval.contains,minimum,maximum,atBin] using h.2 i lt

private def subset (bins : List Nat) :=
  decide bins.Nodup && bins.all (· < m.bounds.length)

/-- Fewer eligible items than the combined minimum. -/
def shortage (bins : List Nat) :=
  m.subset bins && m.choices.countP (fun row => row.any bins.contains) < (bins.map m.minimum).sum

/-- More items confined to these bins than their combined capacity. -/
def overload (bins : List Nat) :=
  m.subset bins && (bins.map m.maximum).sum < m.choices.countP (fun row => row.all bins.contains)

-- Share the bound count across all eligibility checks.
private def validFast :=
  let size := m.bounds.length
  m.choices.all fun row => row.all (· < size)

@[csimp] private theorem valid_eq : valid = validFast := rfl

-- Keep the list specification for proofs. Compiled checks count each owner
-- once and read both endpoints from the same array entry.
private def acceptsFast (owners : List Nat) :=
  m.valid && eligible m.choices owners &&
    let counts := countByKey id owners
    let limits := m.bounds.toArray
    (List.range limits.size).all fun i =>
      let n := counts[i]?.getD 0
      let bound := limits[i]?
      (bound.map Interval.first).getD 0 ≤ n && n ≤ (bound.map Interval.last).getD 0

@[csimp] private theorem accepts_eq : accepts = acceptsFast := by
  funext m owners
  simp [accepts,acceptsFast,minimum,maximum,countByKey_lookup]
  rfl

private def subsetFast (bins : List Nat) :=
  let size := m.bounds.length
  nodupIndexed bins && bins.all (· < size)

private theorem subset_eq (bins : List Nat) : m.subsetFast bins = m.subset bins := by
  apply Bool.eq_iff_iff.mpr
  simp [subsetFast,subset,nodupIndexed_iff]

-- Certificates may name only a subset of the bins. Hash membership is
-- independent of the order of those bins and retains repeated eligible edges.
private def shortageFast (bins : List Nat) :=
  m.subsetFast bins &&
    let selected := Std.HashSet.ofList bins
    let limits := m.bounds.toArray
    m.choices.countP (fun row => row.any selected.contains) <
      sumBy (fun i => (limits[i]?.map Interval.first).getD 0) bins

private def overloadFast (bins : List Nat) :=
  m.subsetFast bins &&
    let selected := Std.HashSet.ofList bins
    let limits := m.bounds.toArray
    sumBy (fun i => (limits[i]?.map Interval.last).getD 0) bins <
      m.choices.countP (fun row => row.all selected.contains)

private theorem membership (bins : List Nat) :
    (Std.HashSet.ofList bins).contains = bins.contains := by
  funext i
  simp [Std.HashSet.contains_ofList]

@[csimp] private theorem shortage_eq : shortage = shortageFast := by
  funext m bins
  simp only [shortageFast,subset_eq,membership,sumBy_eq,List.getElem?_toArray]
  rfl

@[csimp] private theorem overload_eq : overload = overloadFast := by
  funext m bins
  simp only [overloadFast,subset_eq,membership,sumBy_eq,List.getElem?_toArray]
  rfl

/-- Original item indices whose eligible bins satisfy a predicate. -/
def itemsWhere (test : List Nat → Bool) :=
  indicesWhere test m.choices

theorem itemsWhere_length (test : List Nat → Bool) :
    (m.itemsWhere test).length = m.choices.countP test := by
  exact indicesWhere_length test m.choices

theorem mem_itemsWhere (test : List Nat → Bool) (i : Nat) :
    i ∈ m.itemsWhere test ↔ ∃ row, m.choices[i]? = some row ∧ test row := by
  exact mem_indicesWhere test m.choices i

theorem shortage_bound {bins : List Nat} (h : m.shortage bins) :
    (m.itemsWhere (fun row => row.any bins.contains)).length < (bins.map m.minimum).sum := by
  rw [itemsWhere_length]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem overload_bound {bins : List Nat} (h : m.overload bins) :
    (bins.map m.maximum).sum < (m.itemsWhere (fun row => row.all bins.contains)).length := by
  rw [itemsWhere_length]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

private theorem tally (bins owners : List Nat) (nd : bins.Nodup) :
    (bins.map fun i => owners.count i).sum = owners.countP bins.contains := by
  induction bins with
  | nil => simp; exact (List.countP_eq_zero.mpr (by simp)).symm
  | cons b bs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih tail]
    clear ih
    induction owners with
    | nil => simp
    | cons x xs step =>
      simp only [List.count_cons,List.countP_cons,List.contains_iff_mem,List.mem_cons,
        beq_iff_eq] at step ⊢
      by_cases e : x = b
      · subst x
        simp [fresh] at step ⊢
        omega
      · simp [e] at step ⊢
        omega

private theorem coverage (bins : List Nat) {rows : List (List Nat)} {xs : List Nat}
    (h : eligible rows xs) :
    rows.countP (fun row => row.all bins.contains) ≤ xs.countP bins.contains ∧
    xs.countP bins.contains ≤ rows.countP (fun row => row.any bins.contains) := by
  induction rows generalizing xs with
  | nil => cases xs <;> simp_all [eligible]
  | cons r rs ih =>
    cases xs with
    | nil => simp [eligible] at h
    | cons x xs =>
      simp [eligible] at h
      obtain ⟨low,high⟩ := ih h.2
      have forced : r.all bins.contains → bins.contains x :=
        fun all => List.all_eq_true.mp all x h.1
      have possible : bins.contains x → r.any bins.contains :=
        fun yes => List.any_eq_true.mpr ⟨_,h.1,yes⟩
      simp only [List.countP_cons]
      grind

private theorem bounds_sum (bins owners : List Nat) (good : m.accepts owners)
    (sub : m.subset bins) :
    (bins.map m.minimum).sum ≤ owners.countP bins.contains ∧
    owners.countP bins.contains ≤ (bins.map m.maximum).sum := by
  simp [subset] at sub
  rw [← tally bins owners sub.1]
  simp [accepts] at good
  induction bins with
  | nil => simp
  | cons b bs ih =>
    simp at sub
    have one := good.2 b sub.2.1
    obtain ⟨lo,hi⟩ := ih ⟨sub.1.2,sub.2.2⟩
    simp only [List.map_cons,List.sum_cons]
    omega

theorem impossible {bins : List Nat} (bad : m.shortage bins ∨ m.overload bins)
    (owners : List Nat) : m.accepts owners = false := by
  apply Bool.eq_false_iff.mpr
  intro good
  obtain ⟨forced,possible⟩ := coverage bins (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp good).1).2
  simp only [shortage,overload,Bool.and_eq_true,decide_eq_true_eq] at bad
  rcases bad with h | h <;> have := m.bounds_sum bins owners good h.1 <;> omega

/-- Compare pairs of (owner, item index) in recording order. -/
abbrev PairCheck := Nat × Nat → Nat × Nat → Bool

variable (link : PairCheck)

def acceptsPairs (owners : List Nat) : Bool :=
  m.accepts owners && decide (owners.zipIdx.Pairwise fun a b => link a b)

end Matching
end Gamelib
