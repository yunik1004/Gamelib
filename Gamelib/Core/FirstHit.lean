import Gamelib.Core.Tickets
import Gamelib.Core.Probability
import Gamelib.Core.Threshold

namespace Gamelib.FirstHit

variable {A : Type} (hit : A → Bool)

private def weight (event : A → Bool) (xs : List (A × Nat)) :=
  (xs.map fun x => if event x.1 then x.2 else 0).sum

private theorem split_weight (xs : List (A × Nat)) :
    weight hit xs + weight (fun a => !hit a) xs = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [weight,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : hit x.1 <;> simp [h] at ih ⊢ <;> omega

private theorem probability_weight (d : Distribution A) :
    d.probability hit = (weight hit d.entries : Rat) / ((d.entries.map Prod.snd).sum : Rat) :=
  d.probability_eq_tickets hit

private def total (d : Distribution A) := (d.entries.map Prod.snd).sum
private def misses (d : Distribution A) := weight (fun a => !hit a) d.entries

-- A success on this attempt can be followed by any unused suffix of tickets.
private def build (start prior : Nat) : List (Distribution A) → Nat × List (Option Nat × Nat)
  | [] => (1,[(none,prior)])
  | d :: ds =>
    let tail := build (start+1) (prior * misses hit d) ds
    (total d * tail.1,(some start,prior * weight hit d.entries * tail.1) :: tail.2)

private theorem build_total (start prior : Nat) (ds : List (Distribution A)) :
    (build hit start prior ds).1 = (ds.map total).prod := by
  induction ds generalizing start prior with
  | nil => rfl
  | cons d ds ih => simp [build,ih]

private theorem total_pos (ds : List (Distribution A)) : 0 < (ds.map total).prod := by
  induction ds with
  | nil => simp
  | cons d ds ih => exact Nat.mul_pos d.positive ih

private theorem build_sum (start prior : Nat) (ds : List (Distribution A)) :
    ((build hit start prior ds).2.map Prod.snd).sum = prior * (ds.map total).prod := by
  induction ds generalizing start prior with
  | nil => simp [build]
  | cons d ds ih =>
    simp only [build,build_total,List.map_cons,List.sum_cons,List.prod_cons,ih]
    rw [← Nat.add_mul,← Nat.mul_add]
    unfold misses
    rw [split_weight,Nat.mul_assoc]
    rfl

/-- First matching attempt, numbered from one. Each table is conditional on
missing all earlier attempts. None means the schedule ran out without a hit. -/
def draw (ds : List (Distribution A)) : Distribution (Option Nat) :=
  ⟨(build hit 1 1 ds).2,by rw [build_sum,Nat.one_mul]; exact total_pos ds⟩

theorem draw_total (ds : List (Distribution A)) :
    ((draw hit ds).entries.map Prod.snd).sum = (ds.map fun d => (d.entries.map Prod.snd).sum).prod := by
  simp only [draw,build_sum,Nat.one_mul]
  rfl

private theorem build_keys (start prior : Nat) (ds : List (Distribution A)) :
    ((build hit start prior ds).2.map Prod.fst) =
      (List.range' start ds.length).map some ++ [none] := by
  induction ds generalizing start prior with
  | nil => rfl
  | cons d ds ih => simp [build,ih,List.range']

theorem draw_keys (ds : List (Distribution A)) :
    ((draw hit ds).entries.map Prod.fst) = (List.range' 1 ds.length).map some ++ [none] :=
  build_keys hit 1 1 ds

/-- Failure through an inclusive deadline. A deadline past the last attempt
counts only runs with no success. -/
def unresolved (deadline : Nat) (out : Option Nat) : Bool := out.all (· > deadline)

private theorem build_tail (start prior deadline : Nat) (ds : List (Distribution A)) :
    let n := deadline + 1 - start
    weight (unresolved deadline) (build hit start prior ds).2 =
      prior * ((ds.take n).map (misses hit)).prod * ((ds.drop n).map total).prod := by
  induction ds generalizing start prior with
  | nil => simp [build,weight,unresolved]
  | cons d ds ih =>
    have consWeight (x : Option Nat × Nat) xs :
        weight (unresolved deadline) (x::xs) =
          (if unresolved deadline x.1 then x.2 else 0) + weight (unresolved deadline) xs := rfl
    simp only [build,consWeight,build_total,ih]
    by_cases later : deadline < start
    · simp only [show deadline+1-start = 0 by omega,
        show deadline+1-(start+1) = 0 by omega,show unresolved deadline (some start) = true by simp [unresolved,later],
        ite_true,List.take_zero,List.map_nil,List.prod_nil,Nat.mul_one,List.drop_zero,
        List.map_cons,List.prod_cons]
      rw [← Nat.add_mul,← Nat.mul_add]
      unfold misses
      rw [split_weight,Nat.mul_assoc]
      rfl
    · simp only [show unresolved deadline (some start) = false by simp [unresolved,later],
        Bool.false_eq_true,ite_false]
      rw [show deadline+1-start = deadline+1-(start+1)+1 by omega]
      simp [Nat.mul_assoc]

private theorem ratio_cancel {b c : Nat} (a : Nat) (hb : 0 < b) (hc : 0 < c) :
    ((a * c : Nat) : Rat) / ((b * c : Nat) : Rat) = (a : Rat) / (b : Rat) := by
  have nz : (b : Rat) ≠ 0 := by simp [Nat.ne_of_gt hb]
  have product : (b : Rat) * (c : Rat) ≠ 0 := by
    rw [← Rat.natCast_mul,Ne,Rat.natCast_eq_zero_iff]
    exact Nat.ne_of_gt (Nat.mul_pos hb hc)
  rw [Rat.natCast_mul,Rat.natCast_mul]
  have eq : ((a : Rat) / b) * ((b : Rat) * c) = (a : Rat) * c := by
    rw [← Rat.mul_assoc,Rat.div_mul_cancel nz]
  rw [← eq,Rat.mul_div_cancel product]

/-- Probability of a first hit by the given attempt, using only the requested prefix. -/
def probabilityBy (ds : List (Distribution A)) (deadline : Nat) : Rat :=
  let early := ds.take deadline
  let all := (early.map total).prod
  let failed := (early.map (misses hit)).prod
  ((all - failed : Nat) : Rat) / (all : Rat)

theorem probabilityBy_eq (ds : List (Distribution A)) (deadline : Nat) :
    probabilityBy hit ds deadline =
      (draw hit ds).probability (fun out => !unresolved deadline out) := by
  let d := draw hit ds
  have mass : (d.entries.map Prod.snd).sum =
      ((ds.take deadline).map total).prod * ((ds.drop deadline).map total).prod := by
    rw [← List.prod_append,← List.map_append,List.take_append_drop]
    exact draw_total hit ds
  have tail : weight (unresolved deadline) d.entries =
      ((ds.take deadline).map (misses hit)).prod * ((ds.drop deadline).map total).prod := by
    simpa only [d,draw,Nat.add_sub_cancel,Nat.one_mul] using build_tail hit 1 1 deadline ds
  have split := split_weight (unresolved deadline) d.entries
  rw [mass,tail] at split
  rw [probability_weight]
  change _ = (weight (fun out => !unresolved deadline out) d.entries : Rat) /
    ((d.entries.map Prod.snd).sum : Rat)
  rw [mass,Nat.eq_sub_of_add_eq' split]
  unfold probabilityBy
  dsimp only
  rw [← Nat.sub_mul]
  exact (ratio_cancel _ (total_pos _) (total_pos _)).symm

/-- First attempt by which every positive-weight run has succeeded. -/
def guarantee : List (Distribution A) → Option Nat
  | [] => none
  | d :: ds => if misses hit d = 0 then some 1 else (guarantee ds).map (· + 1)

private theorem guarantee_zero (ds : List (Distribution A)) (n : Nat) :
    (guarantee hit ds).any (· ≤ n) ↔ ((ds.take n).map (misses hit)).prod = 0 := by
  induction ds generalizing n with
  | nil => simp [guarantee]
  | cons d ds ih =>
    cases n with
    | zero =>
      cases h : guarantee hit ds <;> by_cases z : misses hit d = 0 <;> simp [guarantee,z,h]
    | succ n =>
      by_cases z : misses hit d = 0
      · simp [guarantee,z]
      · simp [guarantee,z,Nat.mul_eq_zero]
        specialize ih n
        cases h : guarantee hit ds <;> simpa [h] using ih

theorem guarantee_iff (ds : List (Distribution A)) (deadline : Nat) :
    (guarantee hit ds).any (· ≤ deadline) ↔ probabilityBy hit ds deadline = 1 := by
  rw [guarantee_zero]
  have pos := total_pos (ds.take deadline)
  unfold probabilityBy
  dsimp only
  generalize (List.map total (ds.take deadline)).prod = b at *
  generalize (List.map (misses hit) (ds.take deadline)).prod = a
  have nz : (b : Rat) ≠ 0 := by simp [Nat.ne_of_gt pos]
  constructor
  · rintro rfl
    rw [Nat.sub_zero,← Rat.mul_div_cancel (a := 1) nz,Rat.one_mul]
  · intro eq
    have same := Rat.div_mul_cancel (a := ((b-a : Nat) : Rat)) nz
    rw [eq,Rat.one_mul,Rat.natCast_inj] at same
    omega

/-- Expected attempts spent before success or exhaustion, counting all misses. -/
def expectedAttempts (ds : List (Distribution A)) : Rat :=
  (draw hit ds).expectation fun out => (out.getD ds.length : Rat)

theorem probabilityBy_mono (ds : List (Distribution A)) {a b : Nat} (le : a ≤ b) :
    probabilityBy hit ds a ≤ probabilityBy hit ds b := by
  rw [probabilityBy_eq,probabilityBy_eq]
  apply Distribution.probability_mono
  rintro ⟨out,_⟩ _
  cases out <;> simp [unresolved] <;> omega

/-- Attempt zero is eligible. An absent result rules out the target at every deadline. -/
def DeadlineSpec (ds : List (Distribution A)) (goal : Rat → Prop) : Option Nat → Prop
  | none => ∀ k, ¬ goal (probabilityBy hit ds k)
  | some n => n ≤ ds.length ∧ goal (probabilityBy hit ds n) ∧
      ∀ k, goal (probabilityBy hit ds k) → n ≤ k

-- Carry the denominator and the all-miss weight. Comparing scaled integers
-- avoids constructing a new rational quotient at every step.
private def seek (test : Nat → Nat → Bool) (elapsed all failed : Nat) :
    List (Distribution A) → Option Nat
  | [] => if test (all-failed) all then some elapsed else none
  | d :: ds =>
    if test (all-failed) all then some elapsed
    else seek test (elapsed+1) (all * total d) (failed * misses hit d) ds

private theorem seek_spec (test : Nat → Nat → Bool) (goal : Rat → Prop)
    (check : ∀ a b : Nat, 0 < b → (test a b ↔ goal ((a : Rat) / b)))
    (ds : List (Distribution A)) :
    DeadlineSpec hit ds goal (seek hit test 0 1 1 ds) := by
  suffices scan : ∀ (rest : List (Distribution A)) (n : Nat),
      rest = ds.drop n → n ≤ ds.length →
      (∀ k, goal (probabilityBy hit ds k) → n ≤ k) →
      DeadlineSpec hit ds goal (seek hit test n ((ds.take n).map total).prod
        ((ds.take n).map (misses hit)).prod rest) from
    scan ds 0 (by simp) (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  intro rest
  induction rest with
  | nil =>
    intro n eq le prior
    have len := congrArg List.length eq
    simp at len
    rw [seek]
    split
    · rename_i yes
      exact ⟨le,(check _ _ (total_pos _)).mp yes,prior⟩
    · rename_i no
      intro k ok
      have later := prior k ok
      have same : ds.take k = ds.take n := by
        rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
      apply no
      apply (check _ _ (total_pos _)).mpr
      unfold probabilityBy at ok
      rwa [same] at ok
  | cons d rest ih =>
    intro n eq le prior
    rw [seek]
    split
    · rename_i yes
      exact ⟨le,(check _ _ (total_pos _)).mp yes,prior⟩
    · rename_i no
      have len := congrArg List.length eq
      simp at len
      have tail : rest = ds.drop (n+1) := by
        rw [← List.drop_drop,← eq]
        rfl
      have next : ds.take (n+1) = ds.take n ++ [d] := by
        rw [List.take_add_one,← List.head?_drop,← eq]
        rfl
      have earlier : ∀ k, goal (probabilityBy hit ds k) → n+1 ≤ k := by
        intro k ok
        have := prior k ok
        by_cases same : n = k
        · subst k
          exact (no ((check _ _ (total_pos _)).mpr ok)).elim
        · omega
      simpa only [next,List.map_append,List.prod_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,Nat.mul_one] using ih (n+1) tail (by omega) earlier

/-- First deadline at which the cumulative success probability reaches the target. -/
def firstAtLeast (ds : List (Distribution A)) (target : Rat) :=
  seek hit (fun a b => decide (target * (b : Rat) ≤ (a : Rat))) 0 1 1 ds

/-- First deadline at which the cumulative success probability exceeds the target. -/
def firstAbove (ds : List (Distribution A)) (target : Rat) :=
  seek hit (fun a b => decide (target * (b : Rat) < (a : Rat))) 0 1 1 ds

theorem firstAtLeast_spec (ds : List (Distribution A)) (target : Rat) :
    DeadlineSpec hit ds (target ≤ ·) (firstAtLeast hit ds target) := by
  apply seek_spec
  intro a b pos
  simp only [decide_eq_true_eq,← Rat.not_lt,Rat.div_lt_iff (Rat.natCast_pos.mpr pos)]

theorem firstAbove_spec (ds : List (Distribution A)) (target : Rat) :
    DeadlineSpec hit ds (target < ·) (firstAbove hit ds target) := by
  apply seek_spec
  intro a b pos
  simp only [decide_eq_true_eq,Rat.lt_div_iff (Rat.natCast_pos.mpr pos)]

private theorem deadline_iff {ds : List (Distribution A)} {goal : Rat → Prop}
    {result : Option Nat} (spec : DeadlineSpec hit ds goal result)
    (up : ∀ {a b}, goal a → a ≤ b → goal b) (n : Nat) :
    result.any (· ≤ n) ↔ goal (probabilityBy hit ds n) := by
  cases result with
  | none => exact iff_of_false (by simp) (spec n)
  | some k =>
    rw [Option.any_some,decide_eq_true_eq]
    exact ⟨fun le => up spec.2.1 (probabilityBy_mono hit ds le),spec.2.2 n⟩

theorem firstAtLeast_iff (ds : List (Distribution A)) (target : Rat) (n : Nat) :
    (firstAtLeast hit ds target).any (· ≤ n) ↔ target ≤ probabilityBy hit ds n :=
  deadline_iff hit (firstAtLeast_spec hit ds target) (fun ok le => Rat.le_trans ok le) n

theorem firstAbove_iff (ds : List (Distribution A)) (target : Rat) (n : Nat) :
    (firstAbove hit ds target).any (· ≤ n) ↔ target < probabilityBy hit ds n :=
  deadline_iff hit (firstAbove_spec hit ds target)
    (fun ok le => Rat.not_le.mp fun bad => Rat.not_le.mpr ok (Rat.le_trans le bad)) n

theorem probabilityBy_le_one (ds : List (Distribution A)) (deadline : Nat) :
    probabilityBy hit ds deadline ≤ 1 := by
  unfold probabilityBy
  dsimp only
  apply Rat.not_lt.mp
  rw [Rat.lt_div_iff (Rat.natCast_pos.mpr (total_pos _)),Rat.one_mul,Rat.natCast_lt_natCast]
  exact Nat.not_lt.mpr (Nat.sub_le ..)

theorem firstAtLeast_one (ds : List (Distribution A)) :
    firstAtLeast hit ds 1 = guarantee hit ds := by
  have same (n : Nat) :
      (firstAtLeast hit ds 1).any (· ≤ n) ↔ (guarantee hit ds).any (· ≤ n) := by
    rw [firstAtLeast_iff,guarantee_iff]
    exact ⟨Rat.le_antisymm (probabilityBy_le_one hit ds n),fun eq => by rw [eq]; exact Rat.le_refl⟩
  cases x : firstAtLeast hit ds 1 <;> cases y : guarantee hit ds <;> simp [x,y] at same ⊢
  · exact Nat.lt_irrefl _ (same _)
  · exact Nat.lt_irrefl _ (same _)
  · rename_i a b
    exact Nat.le_antisymm ((same b).mpr (Nat.le_refl _)) ((same a).mp (Nat.le_refl _))

/-- The cost is paid before drawing from the table, including on a hit. -/
structure Attempt (A : Type) where
  cost : Nat
  table : Distribution A

/-- Cost of the first n attempts, capped at the end of the schedule. -/
def costThrough (steps : List (Attempt A)) (n : Nat) : Nat :=
  ((steps.take n).map Attempt.cost).sum

private def funded (done budget : Nat) : List (Attempt A) → Nat
  | [] => done
  | step :: steps =>
    if step.cost ≤ budget then funded (done+1) (budget-step.cost) steps else done

/-- Stop before the first unaffordable attempt. Free attempts remain available
when the balance reaches zero. -/
def affordable (steps : List (Attempt A)) (budget : Nat) : Nat := funded 0 budget steps

private theorem funded_iff (steps : List (Attempt A)) (done budget n : Nat) :
    done + n ≤ funded done budget steps ↔ n ≤ steps.length ∧ costThrough steps n ≤ budget := by
  induction steps generalizing done budget n with
  | nil => simp [funded,costThrough]; omega
  | cons step steps ih =>
    rw [funded]
    split
    · rename_i enough
      cases n with
      | zero =>
        have h := (ih (done+1) (budget-step.cost) 0).mpr (by simp [costThrough])
        simp [costThrough]
        omega
      | succ n =>
        rw [show done + (n+1) = done+1+n by omega,ih]
        simp [costThrough,Nat.le_sub_iff_add_le enough,Nat.add_comm]; omega
    · cases n <;> simp [costThrough] <;> omega

theorem affordable_iff (steps : List (Attempt A)) (budget n : Nat) :
    n ≤ affordable steps budget ↔ n ≤ steps.length ∧ costThrough steps n ≤ budget := by
  simpa only [Nat.zero_add,affordable] using funded_iff steps 0 budget n

/-- Cumulative success probability when the next attempt must be paid in full. -/
def probabilityWithin (steps : List (Attempt A)) (budget : Nat) : Rat :=
  let n := affordable steps budget
  probabilityBy hit ((steps.take n).map Attempt.table) n

theorem probabilityWithin_eq (steps : List (Attempt A)) (budget : Nat) :
    probabilityWithin hit steps budget =
      probabilityBy hit (steps.map Attempt.table) (affordable steps budget) := by
  simp only [probabilityWithin,probabilityBy,List.map_take,List.take_take,Nat.min_self]

theorem probabilityWithin_mono (steps : List (Attempt A)) {a b : Nat} (le : a ≤ b) :
    probabilityWithin hit steps a ≤ probabilityWithin hit steps b := by
  rw [probabilityWithin_eq,probabilityWithin_eq]
  apply probabilityBy_mono
  obtain ⟨len,paid⟩ := (affordable_iff steps a _).mp (Nat.le_refl _)
  exact (affordable_iff steps b _).mpr ⟨len,Nat.le_trans paid le⟩

/-- Minimum starting balance to reach the target. Attempts must follow list order. -/
def minimumBudget (steps : List (Attempt A)) (target : Rat) : Option Nat :=
  (firstAtLeast hit (steps.map Attempt.table) target).map (costThrough steps)

theorem minimumBudget_iff (steps : List (Attempt A)) (target : Rat) (budget : Nat) :
    (minimumBudget hit steps target).any (· ≤ budget) ↔
      target ≤ probabilityWithin hit steps budget := by
  rw [probabilityWithin_eq,← firstAtLeast_iff,minimumBudget]
  have spec := firstAtLeast_spec hit (steps.map Attempt.table) target
  cases h : firstAtLeast hit (steps.map Attempt.table) target with
  | none => rfl
  | some n =>
    rw [h] at spec
    have len : n ≤ steps.length := by simpa using spec.1
    simp [affordable_iff,len]

theorem minimumBudget_spec (steps : List (Attempt A)) (target : Rat) :
    match minimumBudget hit steps target with
    | none => ∀ b, ¬ target ≤ probabilityWithin hit steps b
    | some b => target ≤ probabilityWithin hit steps b ∧
        ∀ other, target ≤ probabilityWithin hit steps other → b ≤ other := by
  have eq := minimumBudget_iff hit steps target
  cases h : minimumBudget hit steps target with
  | none => simpa [h] using eq
  | some b =>
    simp only [h,Option.any_some,decide_eq_true_eq] at eq
    exact ⟨(eq b).mp (Nat.le_refl _),fun other => (eq other).mpr⟩

private def costs (steps : List (Attempt A)) :=
  ((steps.map Attempt.cost).scanl (· + ·) 0).toArray

private theorem cost_lookup (steps : List (Attempt A)) (n : Nat) :
    ((costs steps)[min n steps.length]?).getD 0 = costThrough steps n := by
  have short : min n steps.length ≤ (steps.map Attempt.cost).length := by simp only [List.length_map]; exact Nat.min_le_right _ _
  have same : (steps.map Attempt.cost).take (min n steps.length) =
      (steps.map Attempt.cost).take n := by
    by_cases le : n ≤ steps.length
    · rw [Nat.min_eq_left le]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp),
        List.take_of_length_le (by simp; omega)]
  simp only [costs,List.getElem?_toArray,List.getElem?_scanl,ite_eq_left short,same,
    Option.getD_some,costThrough,List.map_take,List.sum_eq_foldl]

/-- Joint distribution of the first successful attempt and actual spending.
A run with no hit pays for all funded attempts. -/
def spending (steps : List (Attempt A)) (budget : Nat) : Distribution (Option Nat × Nat) :=
  let paid := steps.take (affordable steps budget)
  let sums := costs paid
  let count := paid.length
  (draw hit (paid.map Attempt.table)).map fun out =>
    (out,(sums[min (out.getD count) count]?).getD 0)

theorem spending_eq (steps : List (Attempt A)) (budget : Nat) :
    let paid := steps.take (affordable steps budget)
    spending hit steps budget =
      (draw hit (paid.map Attempt.table)).map fun out =>
        (out,costThrough paid (out.getD paid.length)) := by
  unfold spending
  dsimp only
  simp only [cost_lookup]

theorem spending_bound (steps : List (Attempt A)) (budget : Nat) :
    ∀ entry ∈ (spending hit steps budget).entries, entry.1.2 ≤ budget := by
  rw [spending_eq]
  intro entry mem
  obtain ⟨⟨out,w⟩,_,rfl⟩ := List.mem_map.mp mem
  let n := affordable steps budget
  let count := out.getD (steps.take n).length
  have le : min count n ≤ n := Nat.min_le_right _ _
  have paid := ((affordable_iff steps budget _).mp le).2
  change costThrough (steps.take n) count ≤ budget
  simpa only [costThrough,List.take_take] using paid

/-- Mean cost, including runs that exhaust the affordable prefix without a hit. -/
def expectedSpend (steps : List (Attempt A)) (budget : Nat) : Rat :=
  (spending hit steps budget).expectation (fun out => (out.2 : Rat))

theorem draw_probability (ds : List (Distribution A)) (n : Nat) (bound : ds.length ≤ n) :
    (draw hit ds).probability Option.isSome = probabilityBy hit ds n := by
  rw [probabilityBy_eq]
  unfold Distribution.probability Distribution.expectation
  dsimp only
  apply congrArg (fun x : List Rat => x.sum / (((draw hit ds).entries.map Prod.snd).sum : Rat))
  apply List.map_congr_left
  rintro ⟨out,w⟩ mem
  have key : out ∈ (draw hit ds).entries.map Prod.fst := List.mem_map_of_mem mem
  rw [draw_keys] at key
  cases out with
  | none => simp [unresolved]
  | some k =>
    simp [List.mem_range'] at key
    have le : k ≤ n := by omega
    simp [unresolved,le]

theorem spending_probability (steps : List (Attempt A)) (budget : Nat) :
    (spending hit steps budget).probability (fun x => x.1.isSome) =
      probabilityWithin hit steps budget := by
  rw [spending_eq,probabilityWithin,← draw_probability hit _ _ (by
    simp only [List.length_map,List.length_take]
    exact Nat.min_le_left _ _)]
  simp only [Distribution.probability,Distribution.expectation,Distribution.map,
    List.map_map,Function.comp_def]

end Gamelib.FirstHit

namespace Gamelib.FirstHit

/-- Total rewards earned and consecutive misses since the last reward. -/
structure Streak where
  hits : Nat
  misses : Nat
  deriving Repr, DecidableEq, Hashable

namespace Streak
variable {A : Type} (hit : A → Bool) (tables : List (Distribution A))

/-- Index the next draw by consecutive misses. A hit restarts the schedule.
Exhausting the tables guarantees a hit on the following draw. -/
def step (s : Streak) : Distribution Streak :=
  match tables[s.misses]? with
  | none => .certain ⟨s.hits+1,0⟩
  | some d => d.map fun a =>
    if hit a then ⟨s.hits+1,0⟩ else ⟨s.hits,s.misses+1⟩

theorem step_forced (s : Streak) (due : tables.length ≤ s.misses) :
    step hit tables s = .certain ⟨s.hits+1,0⟩ := by
  simp [step,List.getElem?_eq_none due]

/-- Continue an existing session, retaining both counters. -/
def advance (s : Streak) (draws : Nat) :=
  (Distribution.certain s).evolve (step hit tables) draws

/-- Start counting new rewards with the supplied number of preceding misses.
A counter beyond the last table is already due for a reward. -/
def outcomes (carry draws : Nat) := advance hit tables ⟨0,min carry tables.length⟩ draws

theorem advance_add (s : Streak) (a b : Nat) :
    advance hit tables s (a+b) = (advance hit tables s a).evolve (step hit tables) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [advance,Distribution.evolve,Nat.add_succ,Nat.repeat.eq_2] at ih ⊢
    rw [ih]

theorem step_cases (s : Streak) {t : Streak}
    (mem : t ∈ (step hit tables s).entries.map Prod.fst) :
    t = ⟨s.hits+1,0⟩ ∨ (s.misses < tables.length ∧ t = ⟨s.hits,s.misses+1⟩) := by
  cases h : tables[s.misses]? with
  | none => simp [step,h,Distribution.certain] at mem; exact .inl mem
  | some d =>
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    simp only [step,h,Distribution.map,List.map_map,List.mem_map,Function.comp_def] at mem
    obtain ⟨⟨a,w⟩,_,eq⟩ := mem
    cases ha : hit a <;> simp [ha] at eq <;> grind

/-- Every possible result respects the reward cap and the maximum gap.
The final inequality accounts for the unfinished cycle as well. -/
theorem outcomes_bounds (carry draws : Nat) {t : Streak}
    (mem : t ∈ (outcomes hit tables carry draws).entries.map Prod.fst) :
    t.hits ≤ draws ∧ t.misses ≤ tables.length ∧
      min carry tables.length + draws ≤ t.hits * (tables.length+1) + t.misses := by
  apply Distribution.evolve_preserves (Distribution.certain (Streak.mk 0 (min carry tables.length)))
    (step hit tables) (fun n u => u.hits ≤ n ∧ u.misses ≤ tables.length ∧
      min carry tables.length + n ≤ u.hits * (tables.length+1) + u.misses) _ _ draws t mem
  · intro x hx
    simp [Distribution.certain] at hx
    subst x
    simp [Nat.min_le_right]
  · intro n x hx y hy
    rcases step_cases hit tables x hy with rfl | ⟨lt,rfl⟩
    · simp only [Nat.succ_mul]
      omega
    · simp only
      omega

/-- Probability of collecting at least the requested number of new rewards. -/
def chance (carry draws target : Nat) : Rat :=
  (outcomes hit tables carry draws).probability (fun s => target ≤ s.hits)

private theorem certain_event {X : Type} (d : Distribution X) (event : X → Bool)
    (all : ∀ t ∈ d.entries.map Prod.fst, event t) : d.probability event = 1 := by
  have eq : d.matchingTickets event = (d.entries.map Prod.snd).sum := by
    unfold Distribution.matchingTickets
    congr 1
    apply List.map_congr_left
    intro x hx
    simp [all x.1 (List.mem_map_of_mem hx)]
  rw [d.probability_eq_tickets,eq,← Rat.mul_div_cancel (a := 1)
    (Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive)),Rat.one_mul]

/-- The forced draws alone suffice at this bound. Tables with certain hits
can meet the same target earlier. -/
theorem chance_one (carry draws target : Nat)
    (due : target * (tables.length+1) ≤ min carry tables.length + draws) :
    chance hit tables carry draws target = 1 := by
  apply certain_event
  intro t mem
  have h := outcomes_bounds hit tables carry draws mem
  simp only [decide_eq_true_eq]
  by_cases lt : t.hits < target
  · have le := Nat.mul_le_mul_right (tables.length+1) lt
    rw [Nat.succ_mul] at le
    omega
  · omega

theorem chance_mono (carry target : Nat) {a b : Nat} (le : a ≤ b) :
    chance hit tables carry a target ≤ chance hit tables carry b target := by
  induction le with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    apply Rat.le_trans ih
    let d := outcomes hit tables carry n
    change d.probability _ ≤ ((d.bind (step hit tables)).compact).probability _
    rw [Distribution.probability_compact,Distribution.probability_bind]
    apply Distribution.expectation_mono
    intro x _
    dsimp only
    split
    · rename_i enough
      suffices eq : (step hit tables x).probability (fun s => target ≤ s.hits) = 1 by
        rw [eq]
        exact Rat.le_refl
      apply certain_event
      intro y hy
      rcases step_cases hit tables x hy with rfl | ⟨_,rfl⟩ <;> simp_all <;> omega
    · exact (Distribution.probability_bounds _ _).1

/-- Least draw count reaching the requested chance of at least `target`
new rewards. The forced draws give a finite search bound. -/
def minimumDraws (carry target : Nat) (rate : Rat) : Option Nat :=
  if 1 < rate then none else
    Threshold.find? (fun n => decide (rate ≤ chance hit tables carry n target))
      (target * (tables.length+1) - min carry tables.length)

theorem minimumDraws_spec (carry target : Nat) (rate : Rat) :
    match minimumDraws hit tables carry target rate with
    | none => 1 < rate
    | some n => rate ≤ chance hit tables carry n target ∧
        ∀ k, rate ≤ chance hit tables carry k target → n ≤ k := by
  unfold minimumDraws
  by_cases possible : 1 < rate
  · simp [possible]
  rw [ite_eq_right possible]
  let limit := target * (tables.length+1) - min carry tables.length
  have spec := Threshold.find_spec (fun n => decide (rate ≤ chance hit tables carry n target))
    (fun n => rate ≤ chance hit tables carry n target) (by simp)
    (fun ok le => Rat.le_trans ok (chance_mono hit tables carry target le)) limit
  unfold limit at spec
  split <;> rename_i h <;> rw [h] at spec
  · have one := chance_one hit tables carry limit target (by unfold limit; omega)
    exact False.elim (spec limit (Nat.le_refl _) (by rw [one]; exact Rat.not_lt.mp possible))
  · exact ⟨spec.1,spec.2.2⟩

end Streak
end Gamelib.FirstHit

namespace Gamelib.FirstHit.Streak
variable {A B : Type}

/-- A weighted reward table whose positive-weight entries all count as hits. -/
structure Guaranteed (hit : A → Bool) where
  table : Distribution A
  valid : table.entries.all (fun e => e.2 == 0 || hit e.1) = true

variable (hit : A → Bool)

/-- Check a guarantee once, keeping the original weights and ticket order. -/
def Guaranteed.check (d : Distribution A) : Option (Guaranteed hit) :=
  if h : d.entries.all (fun e => e.2 == 0 || hit e.1) then some ⟨d,h⟩ else none

theorem Guaranteed.check_iff (d : Distribution A) :
    (Guaranteed.check hit d).isSome ↔ ∀ e ∈ d.entries, 0 < e.2 → hit e.1 := by
  simp [Guaranteed.check,List.all_eq_true]
  grind

variable (tables : List (Distribution A)) (forced : Guaranteed hit)
  (record : B → A → B)

/-- Record every item, including misses. The reward history cannot change the
draw schedule. The current miss count selects the table. -/
def rewardStep (x : Streak × B) : Distribution (Streak × B) :=
  let table := tables[x.1.misses]?.getD forced.table
  table.map fun a =>
    let next : Streak := if hit a then ⟨x.1.hits+1,0⟩ else ⟨x.1.hits,x.1.misses+1⟩
    (next,record x.2 a)

private theorem forced_mean (score : Streak → Rat) (s : Streak) :
    forced.table.expectation (fun a =>
      score (if hit a then ⟨s.hits+1,0⟩ else ⟨s.hits,s.misses+1⟩)) = score ⟨s.hits+1,0⟩ := by
  let c := score ⟨s.hits+1,0⟩
  have mean : forced.table.expectation (fun _ => c) = c := by
    simpa [Rat.add_zero,Distribution.expectation_zero] using
      forced.table.expectation_add_const c (fun _ => 0)
  refine Eq.trans ?_ mean
  unfold Distribution.expectation
  dsimp only
  congr 2
  apply List.map_congr_left
  intro e mem
  have good := List.all_eq_true.mp forced.valid e mem
  rcases Bool.or_eq_true_iff.mp good with zero | yes
  · simp [beq_iff_eq.mp zero,Rat.mul_zero]
  · simp [yes,c]

theorem rewardStep_expectation (x : Streak × B) (score : Streak → Rat) :
    (rewardStep hit tables forced record x).expectation (fun y => score y.1) =
      (step hit tables x.1).expectation score := by
  unfold rewardStep step
  cases h : tables[x.1.misses]? with
  | none =>
    simp only [Distribution.expectation_map,Option.getD_none,Distribution.expectation_certain]
    exact forced_mean hit forced score x.1
  | some d => simp [Distribution.expectation_map]

variable [DecidableEq B]

/-- Continue from an observed pair of counters and inventory. Equal pairs
merge after each draw. -/
def advanceRewards (start : Streak × B) (draws : Nat) :=
  (Distribution.certain start).evolve (rewardStep hit tables forced record) draws

/-- Track new reward counts and a caller-defined inventory together.
Carry over misses up to the forced draw, as in `outcomes`. -/
def rewards (initial : B) (carry draws : Nat) :=
  advanceRewards hit tables forced record (⟨0,min carry tables.length⟩,initial) draws

/-- Ignoring the inventory gives the original counter model for every score,
even when the guaranteed table contains several different prizes. -/
theorem advanceRewards_expectation (start : Streak × B) (draws : Nat) (score : Streak → Rat) :
    (advanceRewards hit tables forced record start draws).expectation (fun y => score y.1) =
      (advance hit tables start.1 draws).expectation score := by
  simp only [advanceRewards,advance,Distribution.expectation_evolve,Distribution.expectation_certain]
  induction draws generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat.eq_2,Nat.repeat.eq_2]
    exact (congrArg (rewardStep hit tables forced record start).expectation
      (funext ih)).trans (rewardStep_expectation hit tables forced record start _)

theorem rewards_probability (initial : B) (carry draws : Nat) (event : Streak → Bool) :
    (rewards hit tables forced record initial carry draws).probability (fun y => event y.1) =
      (outcomes hit tables carry draws).probability event :=
  advanceRewards_expectation hit tables forced record (⟨0,min carry tables.length⟩,initial)
    draws (fun s => if event s then 1 else 0)

/-- Splitting a draw sequence at a session boundary preserves the joint
distribution, including correlations between the inventory and counters. -/
theorem advanceRewards_add (start : Streak × B) (a b : Nat) :
    advanceRewards hit tables forced record start (a+b) =
      (advanceRewards hit tables forced record start a).evolve
        (rewardStep hit tables forced record) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [advanceRewards,Distribution.evolve,Nat.add_succ,Nat.repeat.eq_2] at ih ⊢
    rw [ih]

/-- Prove an inventory invariant by checking how the recorder handles one
item. The induction step may depend on the draw index and both counters. -/
theorem rewards_preserves (initial : B) (carry draws : Nat)
    (inv : Nat → Streak → B → Prop)
    (base : inv 0 ⟨0,min carry tables.length⟩ initial)
    (next : ∀ n s b, inv n s b → ∀ a,
      inv (n+1) (if hit a then ⟨s.hits+1,0⟩ else ⟨s.hits,s.misses+1⟩) (record b a)) :
    ∀ x ∈ (rewards hit tables forced record initial carry draws).entries.map Prod.fst,
      inv draws x.1 x.2 := by
  refine Distribution.evolve_preserves (Distribution.certain (Streak.mk 0 (min carry tables.length),initial))
    (rewardStep hit tables forced record) (fun n x => inv n x.1 x.2) ?_ ?_ draws
  · simp [Distribution.certain,base]
  · intro n x hx y hy
    simp only [rewardStep,Distribution.map,List.map_map,List.mem_map,Function.comp_def] at hy
    obtain ⟨⟨a,_⟩,_,rfl⟩ := hy
    exact next n x.1 x.2 hx a

/-- Choose ordinary and guaranteed tables from the current inventory.
The miss limit stays fixed even when the inventory changes. -/
structure RewardPolicy (hit : A → Bool) (B : Type) where
  limit : Nat
  ordinary : B → Fin limit → Distribution A
  forced : B → Guaranteed hit
  record : B → A → B

namespace RewardPolicy
variable {hit : A → Bool} (p : RewardPolicy hit B)

/-- Select the table before updating the inventory. -/
def table (s : Streak) (b : B) : Distribution A :=
  if h : s.misses < p.limit then p.ordinary b ⟨s.misses,h⟩ else (p.forced b).table

private theorem mass (xs : List (A × Nat)) :
    ((xs.filter (fun e => 0 < e.2)).map Prod.snd).sum = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih => obtain ⟨a,w⟩ := e; cases w <;> simp_all [List.filter]

/-- Drop zero-weight rows so invariants only need to cover possible items. -/
def step (x : Streak × B) : Distribution (Streak × B) :=
  let d := p.table x.1 x.2
  let live : Distribution A := ⟨d.entries.filter (fun e => 0 < e.2),by rw [mass]; exact d.positive⟩
  live.map fun a =>
    (if hit a then ⟨x.1.hits+1,0⟩ else ⟨x.1.hits,x.1.misses+1⟩,p.record x.2 a)


/-- Count new hits from an initial inventory and a capped miss count. -/
def outcomes (initial : B) (carry draws : Nat) :=
  (Distribution.certain (Streak.mk 0 (min carry p.limit),initial)).evolve p.step draws

/-- Check an invariant on the positive-weight rows of each selected table. -/
theorem preserves (initial : B) (carry draws : Nat) (inv : Nat → Streak → B → Prop)
    (base : inv 0 ⟨0,min carry p.limit⟩ initial)
    (next : ∀ n s b, inv n s b → ∀ a w, (a,w) ∈ (p.table s b).entries → 0 < w →
      inv (n+1) (if hit a then ⟨s.hits+1,0⟩ else ⟨s.hits,s.misses+1⟩) (p.record b a)) :
    ∀ x ∈ (p.outcomes initial carry draws).entries.map Prod.fst, inv draws x.1 x.2 := by
  refine Distribution.evolve_preserves (Distribution.certain (Streak.mk 0 (min carry p.limit),initial))
    p.step (fun n x => inv n x.1 x.2) ?_ ?_ draws
  · simp [Distribution.certain,base]
  · intro n x hx y hy
    simp only [step,Distribution.map,List.map_map,List.mem_map,Function.comp_def,
      List.mem_filter,decide_eq_true_eq] at hy
    obtain ⟨⟨a,w⟩,⟨mem,pos⟩,rfl⟩ := hy
    exact next n x.1 x.2 hx a w mem pos

/-- Changing the odds cannot postpone the forced draw. -/
theorem outcomes_bounds (initial : B) (carry draws : Nat) {x : Streak × B}
    (mem : x ∈ (p.outcomes initial carry draws).entries.map Prod.fst) :
    x.1.hits ≤ draws ∧ x.1.misses ≤ p.limit ∧
      min carry p.limit + draws ≤ x.1.hits * (p.limit+1) + x.1.misses := by
  refine p.preserves initial carry draws (fun n s _ => s.hits ≤ n ∧ s.misses ≤ p.limit ∧
    min carry p.limit + n ≤ s.hits * (p.limit+1) + s.misses) ?_ ?_ x mem
  · simp [Nat.min_le_right]
  · intro n s b ih a w row pos
    split
    · simp only [Nat.succ_mul]; omega
    · have lt : s.misses < p.limit := by
        apply Decidable.byContradiction
        intro due
        rw [table,dite_eq_right due] at row
        have ok := List.all_eq_true.mp (p.forced b).valid (a,w) row
        simp [Nat.ne_of_gt pos] at ok
        contradiction
      simp only
      omega

/-- A worst-case budget for any inventory-dependent tables. -/
theorem chance_one (initial : B) (carry draws target : Nat)
    (due : target * (p.limit+1) ≤ min carry p.limit + draws) :
    (p.outcomes initial carry draws).probability (fun x => target ≤ x.1.hits) = 1 := by
  apply certain_event
  intro x mem
  have h := p.outcomes_bounds initial carry draws mem
  simp only [decide_eq_true_eq]
  by_cases lt : x.1.hits < target
  · have le := Nat.mul_le_mul_right (p.limit+1) lt
    rw [Nat.succ_mul] at le
    omega
  · omega

end RewardPolicy

end Gamelib.FirstHit.Streak

namespace Gamelib.FirstHit
variable {S : Type} (step : S → Distribution S) (goal : S → Bool)

private def tickUntil (x : Nat × S) : Distribution (Nat × S) :=
  if goal x.2 then .certain x else (step x.2).map (fun s => (x.1+1,s))

variable [DecidableEq S]

/-- Joint distribution of elapsed steps and state at first success or timeout.
Check the start at time zero and the last state at the inclusive deadline.
Apply `goal` to the returned state to distinguish a last-step win from a timeout. -/
def runUntil (start : S) (deadline : Nat) :=
  (Distribution.certain (0,start)).evolve (tickUntil step goal) deadline

/-- Only a successful run can stop early. -/
theorem runUntil_time (start : S) (deadline : Nat) {x : Nat × S}
    (mem : x ∈ (runUntil step goal start deadline).entries.map Prod.fst) :
    x.1 ≤ deadline ∧ (x.1 < deadline → goal x.2) := by
  refine Distribution.evolve_preserves (Distribution.certain (0,start)) (tickUntil step goal)
    (fun n y => y.1 ≤ n ∧ (y.1 < n → goal y.2)) ?_ ?_ deadline x mem
  · simp [Distribution.certain]
  · intro n y ih z hz
    by_cases h : goal y.2
    · simp [tickUntil,h,Distribution.certain] at hz
      subst z
      exact ⟨Nat.le_succ_of_le ih.1,fun _ => h⟩
    · rw [tickUntil,ite_eq_right h] at hz
      simp only [Distribution.map,List.map_map,List.mem_map,
        Function.comp_def] at hz
      obtain ⟨⟨s,w⟩,_,rfl⟩ := hz
      have eq : y.1 = n := by grind
      simp [eq]

/-- Probability of ever meeting the goal through the deadline, including time zero. -/
def reached (start : S) (deadline : Nat) : Rat :=
  (runUntil step goal start deadline).probability (fun x => goal x.2)

theorem reached_zero (start : S) :
    reached step goal start 0 = if goal start then 1 else 0 := by
  unfold reached runUntil Distribution.probability
  rw [Distribution.expectation_evolve,Nat.repeat.eq_1,Distribution.expectation_certain]

theorem reached_succ (start : S) (n : Nat) :
    reached step goal start (n+1) =
      if goal start then 1 else (step start).expectation (fun s => reached step goal s n) := by
  let score := fun x : Nat × S => if goal x.2 then (1 : Rat) else 0
  let back := fun f x => (tickUntil step goal x).expectation f
  have aux (k : Nat) (i : Nat) (s : S) :
      Nat.repeat back k score (i,s) = reached step goal s k ∧
      (goal s → Nat.repeat back k score (i,s) = 1) := by
    induction k generalizing i s with
    | zero => simp [Nat.repeat.eq_1,score,reached_zero]
    | succ k ih =>
      have eq (j : Nat) : Nat.repeat back (k+1) score (j,s) =
          if goal s then 1 else (step s).expectation (fun t => reached step goal t k) := by
        rw [Nat.repeat.eq_2]
        simp only [back,tickUntil]
        split
        · rename_i h
          rw [Distribution.expectation_certain]
          exact (ih j s).2 h
        · rw [Distribution.expectation_map]
          exact congrArg (step s).expectation (funext fun t => (ih (j+1) t).1)
      rw [eq]
      constructor
      · unfold reached runUntil Distribution.probability
        rw [Distribution.expectation_evolve,Distribution.expectation_certain]
        exact (eq 0).symm
      · intro h; simp [h]
  rw [← (aux (n+1) 0 start).1,Nat.repeat.eq_2]
  simp only [back,tickUntil]
  split
  · rename_i h
    rw [Distribution.expectation_certain]
    exact (aux n 0 start).2 h
  · rw [Distribution.expectation_map]
    exact congrArg (step start).expectation (funext fun t => (aux n 1 t).1)

theorem reached_mono (start : S) {a b : Nat} (le : a ≤ b) :
    reached step goal start a ≤ reached step goal start b := by
  induction le with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    apply Rat.le_trans ih
    let d := runUntil step goal start n
    change d.probability _ ≤ ((d.bind (tickUntil step goal)).compact).probability _
    rw [Distribution.probability_compact,Distribution.probability_bind]
    apply Distribution.expectation_mono
    intro x _
    dsimp only
    split
    · rename_i h
      simp [tickUntil,h,Distribution.probability,Distribution.expectation_certain]
    · exact (Distribution.probability_bounds _ _).1

/-- Earliest deadline meeting a probability threshold, or `none` if the
inclusive cap is too small. The goal may cease to hold after a visit. -/
def minimumDeadline (start : S) (rate : Rat) (cap : Nat) :=
  Threshold.findGrowing? (fun n => decide (rate ≤ reached step goal start n)) cap

theorem minimumDeadline_spec (start : S) (rate : Rat) (cap : Nat) :
    match minimumDeadline step goal start rate cap with
    | none => ∀ n, n ≤ cap → ¬ rate ≤ reached step goal start n
    | some n => rate ≤ reached step goal start n ∧ n ≤ cap ∧
        ∀ k, rate ≤ reached step goal start k → n ≤ k :=
  Threshold.findGrowing_spec _ (fun n => rate ≤ reached step goal start n) (by simp)
    (fun ok le => Rat.le_trans ok (reached_mono step goal start le)) cap

-- The compiler can discard the elapsed time and the successful state when
-- the caller asks only for the probability of a visit.
private def pending (s : S) : Option S := if goal s then none else some s

private def advancePending : Option S → Distribution (Option S)
  | none => .certain none
  | some s => (step s).map (pending goal)

private def frontier (start : S) (n : Nat) :=
  (Distribution.certain (pending goal start)).evolve (advancePending step goal) n

private def visitRate (start : S) (n : Nat) :=
  (frontier step goal start n).probability Option.isNone

private theorem visitRate_eq (start : S) (n : Nat) :
    visitRate step goal start n = reached step goal start n := by
  let score := fun x : Option S => if x.isNone then (1 : Rat) else 0
  let back := fun f x => (advancePending step goal x).expectation f
  have aux (k : Nat) : Nat.repeat back k score none = 1 ∧
      ∀ s, Nat.repeat back k score (pending goal s) = reached step goal s k := by
    induction k with
    | zero =>
      refine ⟨rfl,fun s => ?_⟩
      rw [reached_zero,Nat.repeat.eq_1]
      cases h : goal s <;> simp [score,pending,h]
    | succ k ih =>
      rw [Nat.repeat.eq_2]
      constructor
      · simpa only [back,advancePending,Distribution.expectation_certain] using ih.1
      intro s
      rw [reached_succ]
      unfold pending
      split
      · simp only [back,advancePending,Distribution.expectation_certain]
        exact ih.1
      · simp only [back,advancePending,Distribution.expectation_map]
        exact congrArg (step s).expectation (funext ih.2)
  unfold visitRate frontier Distribution.probability
  rw [Distribution.expectation_evolve,Distribution.expectation_certain]
  exact (aux n).2 start

@[csimp] private theorem reached_fast : @reached = @visitRate := by
  funext S step goal inst start n
  exact (visitRate_eq step goal start n).symm

-- Test each prefix once, reusing the distribution from the previous step.
private def scanDeadline (rate : Rat) (n : Nat) (d : Distribution (Option S)) :
    Nat → Option Nat
  | 0 => if rate ≤ d.probability Option.isNone then some n else none
  | k+1 => if rate ≤ d.probability Option.isNone then some n else
      scanDeadline rate (n+1) (d.bind (advancePending step goal)).compact k

private def firstDeadline (start : S) (rate : Rat) (cap : Nat) :=
  scanDeadline step goal rate 0 (.certain (pending goal start)) cap

private theorem scanDeadline_eq (start : S) (rate : Rat) (cap n k : Nat)
    (total : n + k = cap) (before : ∀ i, i < n → ¬ rate ≤ reached step goal start i) :
    scanDeadline step goal rate n (frontier step goal start n) k =
      minimumDeadline step goal start rate cap := by
  have spec := minimumDeadline_spec step goal start rate cap
  induction k generalizing n with
  | zero =>
    rw [scanDeadline]
    change (if rate ≤ visitRate step goal start n then some n else none) = _
    rw [visitRate_eq]
    split at spec <;> rename_i h <;> rw [h]
    · rw [ite_eq_right (spec n (by omega))]
    · obtain ⟨ok,le,_⟩ := spec
      have eq := Nat.le_of_not_gt (fun lt => before _ lt ok)
      have same : n = _ := Nat.le_antisymm eq (by omega)
      subst n
      rw [ite_eq_left ok]
  | succ k ih =>
    rw [scanDeadline]
    change (if rate ≤ visitRate step goal start n then some n else _) = _
    rw [visitRate_eq]
    split
    · rename_i ok
      split at spec <;> rename_i h <;> rw [h]
      · exact False.elim (spec n (by omega) ok)
      · exact congrArg some (Nat.le_antisymm
          (Nat.le_of_not_gt fun lt => before _ lt spec.1) (spec.2.2 n ok))
    · rename_i no
      apply ih (n+1) (by omega)
      intro i lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | h
      · exact no
      · exact before i h

@[csimp] private theorem minimumDeadline_fast : @minimumDeadline = @firstDeadline := by
  funext S step goal inst start rate cap
  exact (scanDeadline_eq step goal start rate cap 0 cap (by omega) (by simp)).symm

end Gamelib.FirstHit
