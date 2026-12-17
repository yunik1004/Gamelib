import Gamelib.Core.Distribution

/-! Count uniform hands and compute exact match probabilities without replacement. -/

namespace Gamelib.Deck
variable {A : Type}

/-- Choose positions without replacement, retaining input order within each hand.
Equal cards at different positions produce separate entries. -/
def hands : List A → Nat → List (List A)
  | _,0 => [[]]
  | [],_+1 => []
  | x::xs,n+1 => hands xs (n+1) ++ (hands xs n).map (x :: ·)

theorem hand_size {xs : List A} {n : Nat} {h : List A} (mem : h ∈ hands xs n) :
    h.length = n := by
  induction xs generalizing n h with
  | nil => cases n <;> simp [hands] at mem <;> simp [mem]
  | cons x xs ih =>
    cases n with
    | zero => simp [hands] at mem; simp [mem]
    | succ n =>
      rw [hands] at mem
      rcases List.mem_append.mp mem with m | m
      · exact ih m
      obtain ⟨tail,mt,rfl⟩ := List.mem_map.mp m
      simp [ih mt]

theorem hands_empty_iff (xs : List A) (n : Nat) : hands xs n = [] ↔ xs.length < n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [hands]
  | cons x xs ih =>
    cases n <;> simp [hands,ih] <;> omega

variable (test : A → Bool)

def ways (xs : List A) (n k : Nat) :=
  (hands xs n).countP fun h => h.countP test == k

private theorem ways_cons (x : A) (xs : List A) (n k : Nat) :
    ways test (x::xs) (n+1) k = ways test xs (n+1) k +
      if test x then (if k == 0 then 0 else ways test xs n (k-1)) else ways test xs n k := by
  simp only [ways,hands,List.countP_append,List.countP_map,Function.comp_def,List.countP_cons]
  cases h : test x <;> cases k <;> simp

/-- The weight at index k counts hands with exactly k matches. -/
def weights (xs : List A) (n : Nat) :=
  (List.range (n+1)).map fun k => (k,ways test xs n k)

theorem hands_all (xs : List A) : hands xs xs.length = [xs] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [hands,ih,(hands_empty_iff xs (xs.length+1)).mpr (by omega)]

private theorem complement_count (xs : List A) (n m : Nat) (size : n+m = xs.length)
    (p q : Nat → Bool) (mirror : ∀ a b, a+b = xs.countP test → p a = q b) :
    ((hands xs n).countP fun h => p (h.countP test)) =
    ((hands xs m).countP fun h => q (h.countP test)) := by
  induction xs generalizing n m p q with
  | nil =>
    simp at size
    simp [size,hands,mirror 0 0 (by simp)] <;> rfl
  | cons x xs ih =>
    cases n with
    | zero =>
      rw [Nat.zero_add] at size
      rw [size,hands_all,hands]
      simp [mirror 0 _ (Nat.zero_add _)]
    | succ n =>
      cases m with
      | zero =>
        rw [Nat.add_zero] at size
        rw [size,hands_all,hands]
        simp [mirror _ 0 (Nat.add_zero _)] <;> rfl
      | succ m =>
        simp only [List.length_cons] at size
        simp only [List.countP_cons] at mirror
        simp only [hands,List.countP_append,List.countP_map,Function.comp_def,List.countP_cons]
        conv => rhs; rw [Nat.add_comm]
        congr 1
        · apply ih (n+1) m (by omega) p (fun b => q (b + if test x then 1 else 0))
          intro a b hab
          apply mirror
          omega
        · apply ih n (m+1) (by omega) (fun a => p (a + if test x then 1 else 0)) q
          intro a b hab
          apply mirror
          omega

/-- The cards left behind contain all matches outside the hand. -/
theorem complement_ways (xs : List A) {n m k : Nat} (size : n+m = xs.length)
    (hk : k ≤ xs.countP test) :
    ways test xs n k = ways test xs m (xs.countP test - k) := by
  apply complement_count test xs n m size (· == k) (· == xs.countP test - k)
  intro a b hab
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  omega

private theorem too_many (xs : List A) {n k : Nat} (hk : n < k) :
    ways test xs n k = 0 := by
  unfold ways
  rw [List.countP_eq_zero]
  intro h mem
  have : h.countP test ≤ h.length := List.countP_le_length
  rw [hand_size mem] at this
  simp
  omega

private theorem too_few (xs : List A) {n m k : Nat} (size : n+m = xs.length)
    (hk : xs.countP test < k) : ways test xs n k = 0 := by
  have h := complement_count test xs n m size (· == k) (fun _ => false) (by
    intro a b hab
    simp
    omega)
  simpa [ways] using h

/-- Number of ways to select k positions from a group of n. -/
def binomial : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => binomial n (k+1) + binomial n k

/-- Choose matching and nonmatching positions independently. -/
theorem ways_eq_binomial (xs : List A) {n k : Nat} (hk : k ≤ n) :
    ways test xs n k =
      binomial (xs.countP test) k * binomial (xs.countP (fun a => !test a)) (n-k) := by
  induction xs generalizing n k with
  | nil =>
    cases k with
    | zero => cases n <;> simp [ways,hands,binomial]
    | succ k => cases n <;> simp [ways,hands,binomial]
  | cons x xs ih =>
    cases n with
    | zero =>
      have : k = 0 := by omega
      simp [this,ways,hands,binomial]
    | succ n =>
      rw [ways_cons,ih hk,List.countP_cons,List.countP_cons]
      cases h : test x with
      | true =>
        cases k with
        | zero => simp [binomial]
        | succ k =>
          simp [binomial,ih (show k ≤ n by omega),Nat.add_mul]
      | false =>
        by_cases eq : k = n+1
        · subst k
          simp [too_many test xs (n := n) (k := n+1) (by omega),binomial]
        · rw [ih (show k ≤ n by omega),show n+1-k = n-k+1 by omega]
          simp [binomial,Nat.mul_add]

theorem hands_length (xs : List A) (n : Nat) :
    (hands xs n).length = binomial xs.length n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [hands,binomial]
  | cons x xs ih => cases n <;> simp [hands,binomial,ih]

theorem binomial_symm {n k : Nat} (hk : k ≤ n) :
    binomial n k = binomial n (n-k) := by
  have all (m : Nat) : ways (fun _ => true) (List.range n) m m = binomial n m := by
    simpa [binomial] using ways_eq_binomial (fun _ => true) (List.range n) (n := m) (k := m) (by omega)
  have h := complement_ways (fun _ => true) (List.range n) (n := k) (m := n-k)
    (k := k) (by simp; omega) (by simpa using hk)
  simpa [all] using h

private theorem adjacent (n k : Nat) :
    binomial n (k+1) * (k+1) + binomial n k * k = binomial n k * n := by
  induction n generalizing k with
  | zero => cases k <;> simp [binomial]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp [binomial] at h ⊢
      exact h
    | succ k =>
      have a := ih k
      have b := ih (k+1)
      simp only [binomial]
      grind

private def advance (n value k : Nat) := value * (n-k) / (k+1)

private theorem advance_eq (n k : Nat) :
    advance n (binomial n k) k = binomial n (k+1) := by
  unfold advance
  rw [Nat.mul_sub,← adjacent,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

private theorem fold_eq (n k : Nat) :
    (List.range k).foldl (advance n) 1 = binomial n k := by
  induction k with
  | zero => simp [binomial]
  | succ k ih => simp [List.range_succ,ih,advance_eq]

private def row (limit n : Nat) :=
  ((List.range limit).scanl (advance n) 1).toArray

private theorem row_eq (limit n : Nat) {k : Nat} (hk : k ≤ limit) :
    (row limit n)[k]?.getD 0 = binomial n k := by
  simp [row,List.getElem?_scanl,hk,List.take_range,fold_eq]

private def coefficient (n k : Nat) :=
  if n < k then 0 else (List.range (min k (n-k))).foldl (advance n) 1

@[csimp] private theorem binomial_fast : binomial = coefficient := by
  funext n k
  unfold coefficient
  split
  · next over =>
      simpa [hands_length] using congrArg List.length
        ((hands_empty_iff (List.range n) k).mpr (by simpa using over))
  · rw [fold_eq]
    cases Nat.le_total k (n-k) with
    | inl h => rw [Nat.min_eq_left h]
    | inr h => rw [Nat.min_eq_right h,← binomial_symm (by omega)]

private theorem misses (xs : List A) :
    xs.length - xs.countP test = xs.countP (fun a => !test a) := by
  have h : xs.length = xs.countP test + xs.countP (fun a => !test a) := by
    simpa using (List.length_eq_countP_add_countP test (l := xs))
  omega

private def countAt (xs : List A) (n k : Nat) :=
  if xs.length < n ∨ n < k then 0
  else
    let total := xs.countP test
    coefficient total k * coefficient (xs.length-total) (n-k)

@[csimp] private theorem ways_fast : @ways = @countAt := by
  funext A test xs n k
  unfold countAt
  split
  · next h =>
      rcases h with h | h
      · simp [ways,(hands_empty_iff xs n).mpr h]
      · exact too_many test xs h
  · rw [ways_eq_binomial test xs (by omega),binomial_fast]
    simp only [misses]

private structure Counts where
  yes : Array Nat
  no : Array Nat

private def counts (limit size total : Nat) : Counts :=
  ⟨row limit total,row limit (size-total)⟩

private def read (t : Counts) (n k : Nat) :=
  t.yes[k]?.getD 0 * t.no[n-k]?.getD 0

private theorem counts_eq (n : Nat) (xs : List A) {k : Nat} (hk : k ≤ n) :
    read (counts n xs.length (xs.countP test)) n k = ways test xs n k := by
  rw [ways_eq_binomial test xs hk]
  simp [read,counts,misses,row_eq n _ hk,row_eq n _ (Nat.sub_le n k)]

private def tabulate (xs : List A) (n : Nat) :=
  let indices := List.range (n+1)
  if xs.length < n then indices.map fun k => (k,0)
  else if n ≤ xs.length - n then
    let t := counts n xs.length (xs.countP test)
    indices.map fun k => (k,read t n k)
  else
    let m := xs.length - n
    let total := xs.countP test
    let t := counts m xs.length total
    indices.map fun k => (k,if k ≤ total ∧ total-k ≤ m then read t m (total-k) else 0)

@[csimp] private theorem weights_fast : @weights = @tabulate := by
  funext A test xs n
  unfold tabulate weights
  dsimp only
  split
  · next over => simp [ways,(hands_empty_iff xs n).mpr over]
  split
  · apply List.map_congr_left
    intro k mem
    have := List.mem_range.mp mem
    simp [counts_eq test n xs (k := k) (by omega)]
  · apply List.map_congr_left
    intro k _
    have size : n + (xs.length - n) = xs.length := by omega
    by_cases hk : k ≤ xs.countP test
    · rw [complement_ways test xs size hk]
      split
      · next h => rw [counts_eq test _ xs h.2]
      · rw [too_many test xs (by omega)]
    · simp [hk,too_few test xs size (Nat.lt_of_not_ge hk)]

private theorem histogram (hs : List (List A)) (bound : Nat) :
    ((List.range bound).map fun k => hs.countP (fun h => h.countP test == k)).sum =
      hs.countP (fun h => h.countP test < bound) := by
  induction bound with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_singleton,List.sum_singleton]
    clear ih
    induction hs with
    | nil => simp
    | cons h hs ih =>
      simp only [List.countP_cons,decide_eq_true_eq,beq_iff_eq]
      grind

theorem weights_sum (xs : List A) (n : Nat) :
    ((weights test xs n).map Prod.snd).sum = (hands xs n).length := by
  simp only [weights,List.map_map,Function.comp_def,ways,histogram]
  rw [List.countP_eq_length_filter,List.filter_eq_self.mpr]
  intro h m
  have : h.countP test ≤ h.length := List.countP_le_length
  rw [hand_size m] at this
  exact decide_eq_true (by omega)

/-- One ticket per unordered selection of n positions. An overdraw has no distribution. -/
def draw (xs : List A) (n : Nat) : Option (Distribution Nat) :=
  if valid : n ≤ xs.length then
    some ⟨weights test xs n,by
      rw [weights_sum,List.length_pos_iff]
      exact fun empty => Nat.not_lt_of_ge valid ((hands_empty_iff xs n).mp empty)⟩
  else none

theorem draw_none_iff (xs : List A) (n : Nat) :
    draw test xs n = none ↔ xs.length < n := by
  unfold draw
  split <;> simp_all

private theorem selected (hs : List (List A)) (event : Nat → Bool) (ks : List Nat) :
    (ks.map fun k => (if event k then (1 : Rat) else 0) *
      (hs.countP (fun h => h.countP test == k) : Rat)).sum =
    (((ks.map fun k => (hs.filter fun h => event (h.countP test)).countP
      (fun h => h.countP test == k)).sum : Nat) : Rat) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih,List.countP_filter]
    have eq : (fun h : List A => (h.countP test == k) && event (h.countP test)) =
        (fun h => (h.countP test == k) && event k) := by
      funext h
      by_cases e : h.countP test = k
      · rw [e]
      · have no : (h.countP test == k) = false := by simp only [beq_eq_false_iff_ne]; exact e
        simp [no]
    rw [eq]
    cases event k <;> simp

/-- Every predicate on the match count has the same probability as uniform
enumeration of hands, including multiplicities of equal cards. -/
theorem probability_eq {xs : List A} {n : Nat} {d : Distribution Nat}
    (hit : draw test xs n = some d) (event : Nat → Bool) :
    d.probability event =
      ((hands xs n).countP (fun h => event (h.countP test)) : Rat) / (hands xs n).length := by
  unfold draw at hit
  split at hit
  · cases hit
    simp only [Distribution.probability,Distribution.expectation,weights_sum]
    simp only [weights,List.map_map,Function.comp_def,ways,selected,histogram]
    rw [List.countP_filter]
    have eq : (hands xs n).countP (fun h => decide (h.countP test < n+1) && event (h.countP test)) =
        (hands xs n).countP (fun h => event (h.countP test)) := by
      apply List.countP_congr
      intro h mem
      have bound : h.countP test ≤ h.length := List.countP_le_length
      rw [hand_size mem] at bound
      simp [show h.countP test < n+1 by omega]
    rw [eq]
  · contradiction

/-- Probability of exactly k matches. An impossible count has probability zero.
An overdraw has no probability. -/
def probabilityAt (xs : List A) (n k : Nat) : Option Rat :=
  if n ≤ xs.length then some ((ways test xs n k : Rat) / binomial xs.length n)
  else none

theorem probabilityAt_eq (xs : List A) (n k : Nat) :
    probabilityAt test xs n k =
      (draw test xs n).map (fun d => d.probability (· == k)) := by
  unfold probabilityAt
  cases hit : draw test xs n with
  | none => simp [Nat.not_le.mpr ((draw_none_iff test xs n).mp hit)]
  | some d =>
    have valid : n ≤ xs.length := by
      apply Nat.le_of_not_lt
      intro over
      rw [(draw_none_iff test xs n).mpr (by omega)] at hit
      contradiction
    simp [valid,probability_eq test hit,hands_length,ways]

end Gamelib.Deck
