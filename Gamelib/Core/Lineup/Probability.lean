import Gamelib.Core.Lineup.Draw
import Gamelib.Core.Lineup.Slot

namespace Gamelib.Lineup

variable {A : Type}

private theorem add_sums (xs : List Nat) (f h : Nat → Nat) :
    (xs.map (fun x => f x + h x)).sum = (xs.map f).sum + (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem blocks (n k : Nat) (f : Nat → Bool) :
    (List.range (n*k)).countP f =
      ((List.range k).map fun i => (List.range n).countP (fun t => f (k*t+i))).sum := by
  induction n with
  | zero =>
    simp
    induction k with
    | zero => rfl
    | succ k step =>
      rw [List.range_succ,List.map_append,List.sum_append,← step]
      rfl
  | succ n ih =>
    rw [Nat.succ_mul,List.range_add,List.countP_append,ih,List.countP_map]
    simp only [List.range_succ (n := n),List.countP_append,List.countP_singleton]
    rw [add_sums]
    congr 1
    rw [Nat.mul_comm n k]
    generalize List.range k = xs
    induction xs with
    | nil => rfl
    | cons x xs step => rw [List.countP_cons,step,List.map_cons,List.sum_cons,Nat.add_comm]; rfl

private theorem sum_special (n slot a b : Nat) (lt : slot < n+1) :
    ((List.range (n+1)).map fun i => if slot = i then a else b).sum = a + n*b := by
  induction n generalizing slot with
  | zero =>
    have : slot = 0 := by omega
    simp [this]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    cases slot with
    | zero =>
      simp only [Function.comp_def,Nat.zero_ne_add_one,↓reduceIte]
      have same (m : Nat) : ((List.range m).map fun _ => b).sum = m*b := by
        induction m with
        | zero => simp
        | succ m step => rw [List.range_succ,List.map_append,List.sum_append,step,Nat.succ_mul]; simp
      rw [same]
    | succ slot =>
      simp only [Function.comp_def,Nat.succ_ne_zero,Nat.succ.injEq,↓reduceIte]
      rw [ih slot (by omega),Nat.succ_mul]
      omega

variable (test : A → Bool)

-- Track group count, ticket count and matching tickets in one pass.
private def tally : List (List A) → Nat × Nat × Nat
  | [] => (0,1,0)
  | row :: rows =>
    let (n,total,hits) := tally rows
    (n+1,total * (n+1) * row.length,total * row.countP test + n * hits * row.length)

/-- Number of tickets that place a matching value in any one fixed valid slot. -/
def slotCount (groups : List (List A)) := (tally test groups).2.2

private theorem tally_eq (groups : List (List A)) :
    tally test groups = (groups.length,count groups,slotCount test groups) := by
  induction groups with
  | nil => rfl
  | cons row rows ih =>
    unfold slotCount
    rw [tally,ih]
    rfl

private theorem slotCount_cons (row : List A) (rows : List (List A)) :
    slotCount test (row :: rows) =
      count rows * row.countP test + rows.length * slotCount test rows * row.length := by
  rw [slotCount,tally,tally_eq]

private theorem row_sum (row : List A) (a b : Nat) :
    ((List.range row.length).map fun i =>
      (if row[i]?.any test then a else 0) + b).sum = a * row.countP test + b * row.length := by
  induction row with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.any_some]
    rw [ih,List.countP_cons,Nat.mul_succ]
    by_cases h : test x <;> simp [h,Nat.mul_add] <;> omega

private def matchAt (groups : List (List A)) (g slot t : Nat) : Bool :=
  ((drawFrom groups g t).bind fun xs => xs[slot]?).any fun p => test p.value

private theorem matchAt_insert (row : List A) (rows : List (List A)) (g slot : Nat)
    {i pos : Nat} (idx : i < row.length) (posLt : pos < rows.length+1)
    (t) (ht : t ∈ List.range (count rows)) :
    matchAt test (row :: rows) g slot (row.length * ((rows.length+1)*t+pos)+i) =
      if slot = pos then row[i]?.any test
      else matchAt test rows (g+1) (if slot < pos then slot else slot-1) t := by
  obtain ⟨tail,hit⟩ := Option.isSome_iff_exists.mp
    ((drawFrom_iff rows (g+1) t).mpr (List.mem_range.mp ht))
  have len : tail.length = rows.length := by simpa using (drawFrom_spec hit).1.length_eq
  simp only [matchAt,drawFrom,Nat.mul_add_mod,Nat.mod_eq_of_lt idx,
    Nat.mul_add_div (show row.length > 0 by omega),Nat.div_eq_of_lt idx,Nat.add_zero,
    Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt posLt,Nat.mod_eq_of_lt posLt,hit]
  rw [List.getElem?_eq_getElem idx]
  change ((tail.insertIdx pos ⟨g,i,row[i]⟩)[slot]?).any _ = _
  rw [List.getElem?_insertIdx]
  split <;> split <;> try rfl
  all_goals first | omega | (rw [ite_eq_left (by omega)]; rfl)

private theorem frequencies (groups : List (List A)) (g slot : Nat)
    (lt : slot < groups.length) :
    (List.range (count groups)).countP (matchAt test groups g slot) = slotCount test groups := by
  induction groups generalizing g slot with
  | nil => simp at lt
  | cons row rows ih =>
    rw [List.length_cons] at lt
    rw [count,blocks,slotCount_cons,← row_sum]
    congr 1
    apply List.map_congr_left
    intro i hi
    have idx := List.mem_range.mp hi
    rw [blocks,← sum_special rows.length slot _ _ lt]
    congr 1
    apply List.map_congr_left
    intro pos hp
    have posLt := List.mem_range.mp hp
    have reduce := matchAt_insert test row rows g slot idx posLt
    by_cases same : slot = pos
    · subst slot
      have eq := List.countP_congr (l := List.range (count rows))
        (p := fun t => matchAt test (row :: rows) g pos (row.length * ((rows.length+1)*t+pos)+i))
        (q := fun _ => row[i]?.any test) (fun t h => by rw [reduce t h,ite_eq_left rfl])
      rw [eq]
      by_cases yes : row[i]?.any test <;> simp [yes]
    · rw [ite_eq_right same,← ih (g+1) (if slot < pos then slot else slot-1) (by split <;> omega)]
      apply List.countP_congr
      intro t ht
      rw [reduce t ht,ite_eq_right same]

theorem slotCount_eq (groups : List (List A)) (slot : Nat) (lt : slot < groups.length) :
    slotCount test groups =
      (List.range (count groups)).countP fun t =>
        ((draw groups t).bind fun xs => xs[slot]?).any fun p => test p.value :=
  (frequencies test groups 0 slot lt).symm

/-- Exact probability for a zero-based slot under uniform tickets. An invalid
slot or a group with no entries has no probability. -/
def slotProbability (groups : List (List A)) (slot : Nat) : Option Rat :=
  let (n,total,hits) := tally test groups
  if slot < n ∧ 0 < total then some ((hits : Rat) / total) else none

theorem slotProbability_eq (groups : List (List A)) (slot : Nat) :
    slotProbability test groups slot =
      if slot < groups.length ∧ 0 < count groups then
        let hits := (List.range (count groups)).countP fun t =>
          ((draw groups t).bind fun xs => xs[slot]?).any fun p => test p.value
        some ((hits : Rat) / count groups)
      else none := by
  rw [slotProbability,tally_eq]
  dsimp only
  split
  · rename_i ok
    rw [slotCount_eq test groups slot ok.1]
  · rfl


private theorem sum_pair (n a b x y z : Nat) (ha : a < n+1) (hb : b < n+1) (ne : a ≠ b) :
    ((List.range (n+1)).map fun i => if a = i then x else if b = i then y else z).sum =
      x + (y + (n-1)*z) := by
  have eq : (fun i => (if a = i then x else if b = i then y else z) + z) =
      (fun i => (if a = i then x else z) + (if b = i then y else z)) := by
    funext i
    split <;> split <;> grind
  have h := congrArg (fun f => ((List.range (n+1)).map f).sum) eq
  rw [add_sums,add_sums,sum_special n a x z ha,sum_special n b y z hb] at h
  have constant := sum_special n a z z ha
  simp only [ite_self] at constant
  have step : n*z = (n-1)*z + z := by
    rw [← Nat.succ_mul,show (n - 1).succ = n by omega]
  omega

variable (other : A → Bool)

private theorem row_pair (row : List A) (x y z : Nat) :
    ((List.range row.length).map fun i =>
      (if row[i]?.any test then x else 0) + ((if row[i]?.any other then y else 0) + z)).sum =
      x * row.countP test + (y * row.countP other + z * row.length) := by
  rw [add_sums,row_sum]
  have first := row_sum test row x 0
  simp only [Nat.add_zero,Nat.zero_mul] at first
  rw [first]

private structure Counts where
  size : Nat
  total : Nat
  first : Nat
  second : Nat
  both : Nat

private def pairs : List (List A) → Counts
  | [] => ⟨0,1,0,0,0⟩
  | row :: rows =>
    let c := pairs rows
    let a := row.countP test
    let b := row.countP other
    ⟨c.size+1,c.total*(c.size+1)*row.length,
      c.total*a + c.size*c.first*row.length,c.total*b + c.size*c.second*row.length,
      c.second*a + (c.first*b + (c.size-1)*c.both*row.length)⟩

/-- Number of tickets matching both predicates at two distinct valid slots. -/
def pairCount (groups : List (List A)) := (pairs test other groups).both

private theorem pairs_eq (groups : List (List A)) :
    pairs test other groups = ⟨groups.length,count groups,slotCount test groups,
      slotCount other groups,pairCount test other groups⟩ := by
  induction groups with
  | nil => rfl
  | cons row rows ih =>
    unfold pairCount
    rw [pairs,ih,slotCount_cons,slotCount_cons]
    rfl

private theorem pairCount_cons (row : List A) (rows : List (List A)) :
    pairCount test other (row :: rows) =
      slotCount other rows * row.countP test + (slotCount test rows * row.countP other +
        (rows.length-1) * pairCount test other rows * row.length) := by
  rw [pairCount,pairs,pairs_eq]

private theorem pairFrequencies (groups : List (List A)) (g a b : Nat)
    (ha : a < groups.length) (hb : b < groups.length) (ne : a ≠ b) :
    (List.range (count groups)).countP (fun t =>
      matchAt test groups g a t && matchAt other groups g b t) = pairCount test other groups := by
  induction groups generalizing g a b with
  | nil => simp at ha
  | cons row rows ih =>
    rw [List.length_cons] at ha hb
    rw [count,blocks,pairCount_cons,← row_pair]
    congr 1
    apply List.map_congr_left
    intro i hi
    have idx := List.mem_range.mp hi
    rw [blocks,← sum_pair rows.length a b _ _ _ ha hb ne]
    congr 1
    apply List.map_congr_left
    intro pos hp
    have posLt := List.mem_range.mp hp
    let shift := fun j : Nat => if j < pos then j else j-1
    have bound (j : Nat) (lt : j < rows.length+1) (diff : j ≠ pos) : shift j < rows.length := by
      unfold shift
      split <;> omega
    have reduce (p : A → Bool) (s : Nat) := matchAt_insert p row rows g s idx posLt
    rw [List.countP_congr (q := fun t =>
      (if a = pos then row[i]?.any test else matchAt test rows (g+1) (shift a) t) &&
      (if b = pos then row[i]?.any other else matchAt other rows (g+1) (shift b) t))
      (fun t h => by rw [reduce test a t h,reduce other b t h])]
    by_cases first : a = pos
    · have second : b ≠ pos := by omega
      by_cases hit : row[i]?.any test <;>
        simp [first,second,hit,frequencies other rows (g+1) (shift b) (bound b hb second)]
    by_cases second : b = pos
    · by_cases hit : row[i]?.any other <;>
        simp [first,second,hit,frequencies test rows (g+1) (shift a) (bound a ha first)]
    have diff : shift a ≠ shift b := by unfold shift; split <;> split <;> omega
    simp only [first,second,↓reduceIte]
    exact ih (g+1) _ _ (bound a ha first) (bound b hb second) diff

theorem pairCount_eq (groups : List (List A)) (a b : Nat)
    (ha : a < groups.length) (hb : b < groups.length) (ne : a ≠ b) :
    pairCount test other groups = (List.range (count groups)).countP (fun t =>
      matchesSlot test groups a t && matchesSlot other groups b t) :=
  (pairFrequencies test other groups 0 a b ha hb ne).symm

private theorem joint_hits_eq (groups : List (List A)) (a b : Nat)
    (ha : a < groups.length) (hb : b < groups.length) :
    (if a = b then slotCount (fun v => test v && other v) groups
      else pairCount test other groups) =
    (List.range (count groups)).countP (fun t =>
      matchesSlot test groups a t && matchesSlot other groups b t) := by
  split
  · subst b
    rw [slotCount_eq _ groups a ha]
    apply List.countP_congr
    intro t _
    unfold matchesSlot
    cases (draw groups t).bind (fun xs => xs[a]?) <;> rfl
  · exact pairCount_eq test other groups a b ha hb ‹a ≠ b›

/-- Probability that both slot tests pass on a uniform ticket. Equal slots
test one pick. Invalid slots and groups with no valid ticket give none. -/
def jointProbability (groups : List (List A)) (a b : Nat) : Option Rat :=
  if a = b then slotProbability (fun v => test v && other v) groups a
  else
    let c := pairs test other groups
    if a < c.size ∧ b < c.size ∧ 0 < c.total then some ((c.both : Rat) / c.total)
    else none

theorem jointProbability_eq (groups : List (List A)) (a b : Nat) :
    jointProbability test other groups a b =
      if a < groups.length ∧ b < groups.length ∧ 0 < count groups then
        let hits := (List.range (count groups)).countP fun t =>
          matchesSlot test groups a t && matchesSlot other groups b t
        some ((hits : Rat) / count groups)
      else none := by
  simp only [jointProbability,slotProbability,tally_eq,pairs_eq]
  by_cases bounds : a < groups.length ∧ b < groups.length ∧ 0 < count groups
  · rw [ite_eq_left bounds,← joint_hits_eq test other groups a b bounds.1 bounds.2.1]
    simp [bounds.1,bounds.2.1,bounds.2.2]
    split <;> rfl
  · rw [ite_eq_right bounds,ite_eq_right bounds]
    split
    · simp [show ¬ (a < groups.length ∧ 0 < count groups) by omega]
    · rfl

theorem jointProbability_swap (groups : List (List A)) (a b : Nat) :
    jointProbability test other groups a b = jointProbability other test groups b a := by
  rw [jointProbability_eq,jointProbability_eq]
  simp only [and_left_comm,Bool.and_comm]

/-- Probability of the second predicate at the target slot given the first
predicate at the observed slot. Invalid slots or impossible evidence give none. -/
def conditionalProbability (groups : List (List A)) (observed target : Nat) : Option Rat :=
  let c := pairs test other groups
  if observed < c.size ∧ target < c.size ∧ 0 < c.first then
    let hits := if observed = target then slotCount (fun v => test v && other v) groups else c.both
    some ((hits : Rat) / c.first)
  else none

theorem conditionalProbability_eq (groups : List (List A)) (a b : Nat) :
    conditionalProbability test other groups a b =
      let tickets := List.range (count groups)
      let evidence := tickets.countP (matchesSlot test groups a)
      if a < groups.length ∧ b < groups.length ∧ 0 < evidence then
        let hits := tickets.countP fun t => matchesSlot test groups a t && matchesSlot other groups b t
        some ((hits : Rat) / evidence)
      else none := by
  rw [conditionalProbability,pairs_eq]
  dsimp only
  by_cases ha : a < groups.length
  · have first : slotCount test groups =
        (List.range (count groups)).countP (matchesSlot test groups a) :=
      slotCount_eq test groups a ha
    rw [first]
    split
    · rename_i ok
      rw [joint_hits_eq test other groups a b ha ok.2.1]
    · rfl
  · simp [ha]

end Gamelib.Lineup
