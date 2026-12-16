import Gamelib.Verification.Assignment.Optimization
import Gamelib.Core.Foundation
import Std.Data.HashSet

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

/-- Original item indices whose eligible bins satisfy a predicate. -/
def itemsWhere (test : List Nat → Bool) :=
  (m.choices.zipIdx.filter fun x => test x.1).map Prod.snd

theorem itemsWhere_length (test : List Nat → Bool) :
    (m.itemsWhere test).length = m.choices.countP test := by
  conv => rhs; rw [← List.zipIdx_map_fst 0 m.choices,List.countP_map,List.countP_eq_length_filter]
  rw [itemsWhere,List.length_map]
  rfl

theorem mem_itemsWhere (test : List Nat → Bool) (i : Nat) :
    i ∈ m.itemsWhere test ↔ ∃ row, m.choices[i]? = some row ∧ test row := by
  simp [itemsWhere,List.mem_zipIdx_iff_getElem?]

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

private abbrev Path := List (Nat × Nat)

/-- Search alternating edges. On failure return both sides of the exhausted
region so the caller can check the capacity inequality. -/
private def augment (edges : Array (List Nat)) (root : Nat) (free : Nat → Bool)
    (occupants : Nat → List Nat) : Except (List Nat × List Nat) Path := Id.run do
  let mut queue : Array (Nat × Path) := #[(root,[])]
  let mut left := (∅ : Std.HashSet Nat).insert root
  let mut right : Std.HashSet Nat := ∅
  for i in [:edges.size] do
    let some (u,path) := queue[i]? | break
    for v in edges[u]?.getD [] do
      if right.contains v then continue
      right := right.insert v
      let longer := (u,v)::path
      if free v then return .ok longer
      for next in occupants v do
        if left.contains next then continue
        left := left.insert next
        queue := queue.push (next,longer)
  return .error (left.toList.mergeSort,right.toList.mergeSort)

private def reverseEdges (edges : Array (List Nat)) (size : Nat) : Array (List Nat) := Id.run do
  let mut rev := Array.replicate size []
  for i in [:edges.size] do
    for b in edges[i]?.getD [] do
      rev := rev.modify b (i :: ·)
  return rev.map List.reverse

private def candidate : MatchResult := Id.run do
  let edges := m.choices.toArray
  let bounds := m.bounds.toArray
  let items := reverseEdges edges bounds.size
  let mut owners : Array (Option Nat) := Array.replicate edges.size none
  -- Fill minima first, moving existing assignments along alternating paths.
  for hb : b in [:bounds.size] do
    for _ in [:bounds[b].first] do
      match augment items b (fun i => owners[i]?.join.isNone)
          (fun i => owners[i]?.join.toList) with
      | .error (bins,_) => return .shortage bins
      | .ok path =>
        for (bin,i) in path do owners := owners.setIfInBounds i (some bin)
  -- Each intermediate bin exchanges one item. Only the final bin grows.
  let mut used := reverseEdges (owners.map Option.toList) bounds.size
  let mut counts := used.map List.length
  for i in [:edges.size] do
    if owners[i]?.join.isSome then continue
    let free := fun b => counts[b]?.getD 0 < (bounds[b]?.map Interval.last).getD 0
    match augment edges i (fun b => decide (free b)) (fun b => used[b]?.getD []) with
    | .error (_,bins) => return .overload bins
    | .ok path =>
      for (j,bin) in path do
        if let some old := owners[j]?.join then
          used := used.modify old (·.erase j)
          counts := counts.modify old (· - 1)
        owners := owners.setIfInBounds j (some bin)
        used := used.modify bin (j :: ·)
        counts := counts.modify bin (· + 1)
  return .assigned (owners.toList.filterMap id)

/-- Return one owner per item, or the bins that prove the requirements impossible. -/
def solve : MatchResult :=
  if !m.valid then .invalidInput else
    match m.candidate with
    | .assigned xs => if m.accepts xs then .assigned xs else .invalidCertificate
    | .shortage bs => if m.shortage bs then .shortage bs else .invalidCertificate
    | .overload bs => if m.overload bs then .overload bs else .invalidCertificate
    | _ => .invalidCertificate

def ResultSpec : MatchResult → Prop
  | .assigned xs => m.accepts xs
  | .shortage bs => m.shortage bs
  | .overload bs => m.overload bs
  | .invalidInput => m.valid = false
  | .invalidCertificate => True

theorem solve_spec : m.ResultSpec m.solve := by
  unfold solve
  split
  · simpa [ResultSpec] using ‹(!m.valid) = true›
  split
  · split <;> simp_all [ResultSpec]
  · split <;> simp_all [ResultSpec]
  · split <;> simp_all [ResultSpec]
  · trivial

theorem solve_sound {owners : List Nat} (h : m.solve = .assigned owners) :
    m.accepts owners := by
  have ok := m.solve_spec
  rwa [h,ResultSpec] at ok

theorem solve_impossible {bins : List Nat}
    (h : m.solve = .shortage bins ∨ m.solve = .overload bins) (owners : List Nat) :
    m.accepts owners = false := by
  have ok := m.solve_spec
  apply m.impossible (bins := bins)
  rcases h with h | h
  · left
    rwa [h,ResultSpec] at ok
  · right
    rwa [h,ResultSpec] at ok

/-- Compare pairs of (owner, item index) in recording order. -/
abbrev PairCheck := Nat × Nat → Nat × Nat → Bool

variable (link : PairCheck)

def acceptsPairs (owners : List Nat) : Bool :=
  m.accepts owners && decide (owners.zipIdx.Pairwise fun a b => link a b)

private def extend (pre : List Nat) (x : Nat) : Bool :=
  pre.count x < m.maximum x && pre.zipIdx.all fun a => link a (x,pre.length)

private theorem extend_of_accepts {pre rest : List Nat} {x : Nat}
    (ok : m.acceptsPairs link (pre ++ x :: rest)) (lt : x < m.bounds.length) :
    m.extend link pre x := by
  have both := Bool.and_eq_true_iff.mp ok
  have pairs := of_decide_eq_true both.2
  rw [List.zipIdx_append,List.zipIdx_cons,Nat.zero_add] at pairs
  have high := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp both.1).2 x (List.mem_range.mpr lt))).2
  have cap := of_decide_eq_true high
  simp [List.count_append] at cap
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),List.all_eq_true.mpr fun a ha =>
    (List.pairwise_append.mp pairs).2.2 a ha _ (by simp)⟩

private def explore (pre : List Nat) : List (List Nat) → Option (List Nat)
  | [] => if m.acceptsPairs link pre then some pre else none
  | row :: rows => row.findSome? fun x =>
    if m.extend link pre x then explore (pre ++ [x]) rows else none

private theorem explore_sound (pre : List Nat) (rows : List (List Nat)) {xs : List Nat}
    (hit : m.explore link pre rows = some xs) : m.acceptsPairs link xs := by
  induction rows generalizing pre with
  | nil => rw [explore] at hit; split at hit <;> simp_all
  | cons row rows ih =>
    rw [explore] at hit
    obtain ⟨_,x,_,_,eq,_⟩ := List.findSome?_eq_some_iff.mp hit
    split at eq
    · exact ih _ eq
    · contradiction

private theorem explore_complete (pre rest : List Nat) (rows : List (List Nat))
    (valid : rows.all fun row => row.all (· < m.bounds.length))
    (eligibleRest : eligible rows rest) (ok : m.acceptsPairs link (pre ++ rest)) :
    m.explore link pre rows ≠ none := by
  induction rows generalizing pre rest with
  | nil =>
    cases rest with
    | nil => simp [explore,show m.acceptsPairs link pre = true by simpa using ok]
    | cons => contradiction
  | cons row rows ih =>
    cases rest with
    | nil => contradiction
    | cons x rest =>
      simp only [eligible,List.contains_iff_mem,Bool.and_eq_true] at eligibleRest
      simp only [List.all_cons,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at valid
      have step := m.extend_of_accepts link ok (valid.1 x eligibleRest.1)
      intro fail
      rw [explore] at fail
      have next := List.findSome?_eq_none_iff.mp fail x eligibleRest.1
      rw [ite_eq_left step] at next
      exact ih (pre ++ [x]) rest (by simpa using valid.2) eligibleRest.2 (by simpa using ok) next

/-- Reuse a capacity assignment when possible. Otherwise try alternative owners,
rejecting a branch as soon as a pair check or maximum count fails. -/
def solvePairs : Option (List Nat) :=
  match m.solve with
  | .assigned xs => if m.acceptsPairs link xs then some xs else m.explore link [] m.choices
  | .shortage _ | .overload _ | .invalidInput => none
  | .invalidCertificate => m.explore link [] m.choices

theorem solvePairs_spec :
    match m.solvePairs link with
    | some xs => m.acceptsPairs link xs = true
    | none => ∀ xs, m.acceptsPairs link xs = false := by
  have fallback : match m.explore link [] m.choices with
      | some xs => m.acceptsPairs link xs = true
      | none => ∀ xs, m.acceptsPairs link xs = false := by
    cases h : m.explore link [] m.choices with
    | some xs => exact m.explore_sound link _ _ h
    | none =>
      intro xs
      apply Bool.eq_false_iff.mpr
      intro ok
      have good := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
      exact m.explore_complete link [] xs _ good.1 good.2 ok h
  unfold solvePairs
  cases h : m.solve with
  | assigned xs =>
    by_cases ok : m.acceptsPairs link xs
    · simp [ok]
    · simpa only [ite_eq_right ok] using fallback
  | shortage bs => exact fun xs => by simp [acceptsPairs,m.solve_impossible (.inl h) xs]
  | overload bs => exact fun xs => by simp [acceptsPairs,m.solve_impossible (.inr h) xs]
  | invalidInput =>
    have invalid := m.solve_spec
    rw [h,ResultSpec] at invalid
    exact fun xs => by simp [acceptsPairs,accepts,invalid]
  | invalidCertificate => exact fallback

theorem solvePairs_iff :
    (m.solvePairs link).isSome ↔ ∃ owners, m.acceptsPairs link owners := by
  have spec := m.solvePairs_spec link
  cases h : m.solvePairs link <;> rw [h] at spec
  · exact iff_of_false (by simp) (fun ⟨xs,ok⟩ => by simp [spec] at ok)
  · exact iff_of_true rfl ⟨_,spec⟩

private def indexed : List (List Nat) → Nat → List (List (Nat × Nat))
  | [], _ => []
  | row :: rows, i => (row.map fun x => (x,i)) :: indexed rows (i+1)

private theorem picks_indexed (rows : List (List Nat)) (i : Nat) (xs : List (Nat × Nat)) :
    Assignment.Picks (indexed rows i) xs ↔
      eligible rows (xs.map Prod.fst) ∧ xs = (xs.map Prod.fst).zipIdx i := by
  induction rows generalizing i xs with
  | nil => cases xs <;> simp [indexed,Assignment.Picks,eligible]
  | cons row rows ih =>
    cases xs with
    | nil => simp [indexed,Assignment.Picks,eligible]
    | cons p xs =>
      obtain ⟨x,j⟩ := p
      simp [indexed,Assignment.Picks,eligible,List.zipIdx_cons,ih]
      grind

private def quotas : List (Assignment.CountRule (Nat × Nat)) :=
  m.bounds.zipIdx.map fun (bound,i) => ⟨fun p => p.1 == i,bound⟩

private theorem quotas_iff (xs : List (Nat × Nat)) :
    (∀ r ∈ m.quotas, r.accepts xs) ↔
      ∀ i < m.bounds.length, m.minimum i ≤ (xs.map Prod.fst).count i ∧
        (xs.map Prod.fst).count i ≤ m.maximum i := by
  simp only [quotas,List.forall_mem_map,Assignment.CountRule.accepts,decide_eq_true_eq,
    Interval.contains,List.count_eq_countP,List.countP_map,Function.comp_def]
  constructor
  · intro h i hi
    have ok := h (m.bounds[i],i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
    simpa [minimum,maximum,hi] using ok
  · rintro h ⟨bound,i⟩ mem
    have atIndex : m.bounds[i]? = some bound := List.mem_zipIdx_iff_getElem?.mp mem
    simpa [minimum,maximum,atIndex] using h i (List.getElem?_eq_some_iff.mp atIndex).choose

private theorem indexed_iff (xs : List (Nat × Nat)) :
    (Assignment.Valid link (indexed m.choices 0) xs ∧
      (∀ r ∈ m.quotas, r.accepts xs) ∧ m.valid) ↔
      m.acceptsPairs link (xs.map Prod.fst) ∧ xs = (xs.map Prod.fst).zipIdx := by
  simp only [Assignment.Valid,picks_indexed,quotas_iff,acceptsPairs,accepts,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,List.mem_range]
  grind

private def ownerObjective (cost lower : List Nat → Nat)
    (bound : ∀ pre rest, lower pre ≤ cost (pre ++ rest)) :
    Assignment.Objective (Nat × Nat) where
  score xs := cost (xs.map Prod.fst)
  bound rev _ := lower (rev.reverse.map Prod.fst)
  lower rev := by
    intro rows xs _
    rw [List.map_append]
    exact bound _ _

/-- Discard a branch when the lower bound on its prefix cannot improve
the best complete assignment. Both functions see owners in input order. -/
def minimizePairsWith (cost lower : List Nat → Nat)
    (bound : ∀ pre rest, lower pre ≤ cost (pre ++ rest)) : Option (List Nat × Nat) :=
  if m.valid then
    (Assignment.minimizeWithin link (indexed m.choices 0) m.quotas []
      (ownerObjective cost lower bound)).map fun (xs,n) => (xs.map Prod.fst,n)
  else none

theorem minimizePairsWith_spec (cost lower : List Nat → Nat)
    (bound : ∀ pre rest, lower pre ≤ cost (pre ++ rest)) :
    match m.minimizePairsWith link cost lower bound with
    | none => ∀ xs, ¬ m.acceptsPairs link xs
    | some (xs,n) => m.acceptsPairs link xs ∧ n = cost xs ∧
        ∀ ys, m.acceptsPairs link ys → n ≤ cost ys := by
  unfold minimizePairsWith
  by_cases valid : m.valid
  · rw [ite_eq_left valid]
    let objective := ownerObjective cost lower bound
    have spec := Assignment.minimizeWithin_spec link (indexed m.choices 0) m.quotas []
      objective (fun _ => true)
    have iff (xs : List (Nat × Nat)) :
        (Assignment.Valid link (indexed m.choices 0) xs ∧ (∀ r ∈ m.quotas, r.accepts xs)) ↔
        m.acceptsPairs link (xs.map Prod.fst) ∧ xs = (xs.map Prod.fst).zipIdx := by
      simpa only [valid,and_true] using m.indexed_iff link xs
    dsimp only at spec
    cases h : Assignment.minimizeWithin link (indexed m.choices 0) m.quotas [] objective
        (fun _ => true) with
    | none =>
      rw [h] at spec
      intro xs ok
      apply spec xs.zipIdx
      simp [iff,ok]
    | some p =>
      obtain ⟨xs,n⟩ := p
      rw [h] at spec
      refine ⟨(iff xs).mp ⟨spec.1.1,spec.1.2.1⟩ |>.1,spec.2.1,?_⟩
      intro ys ok
      have best := spec.2.2 ys.zipIdx (by simp [iff,ok])
      simpa [objective,ownerObjective] using best
  · rw [ite_eq_right valid]
    simp [acceptsPairs,accepts,valid]

/-- Minimize a cost on complete owner lists. Check pair constraints at each choice
and prune rows that cannot meet the counts. Keep the first assignment on ties. -/
def minimizePairs (cost : List Nat → Nat) : Option (List Nat × Nat) :=
  m.minimizePairsWith link cost (fun _ => 0) (fun _ _ => Nat.zero_le _)

theorem minimizePairs_spec (cost : List Nat → Nat) :
    match m.minimizePairs link cost with
    | none => ∀ xs, ¬ m.acceptsPairs link xs
    | some (xs,n) => m.acceptsPairs link xs ∧ n = cost xs ∧
        ∀ ys, m.acceptsPairs link ys → n ≤ cost ys := by
  exact m.minimizePairsWith_spec link cost (fun _ => 0) (fun _ _ => Nat.zero_le _)

end Matching
end Gamelib
