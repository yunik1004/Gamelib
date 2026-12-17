import Gamelib.Core.Tickets.Count

/-! Compute the first success and its probability on a finite schedule. -/

namespace Gamelib.FirstHit

variable {A : Type} (hit : A → Bool)

private def total (d : Distribution A) := Distribution.totalWeight d.entries
private def misses (d : Distribution A) := d.matchingTickets (fun a => !hit a)

-- A success on this attempt can be followed by any unused suffix of tickets.
private def build (start prior : Nat) : List (Distribution A) → Nat × List (Option Nat × Nat)
  | [] => (1,[(none,prior)])
  | d :: ds =>
    let tail := build (start+1) (prior * misses hit d) ds
    (total d * tail.1,(some start,prior * d.matchingTickets hit * tail.1) :: tail.2)

-- Save each hit's prefix weight, then multiply by the unused suffix on the way back.
private structure Pending where
  attempt : Nat
  weight : Nat
  total : Nat

private def restore (tail : Nat × List (Option Nat × Nat)) (p : Pending) :=
  (p.total * tail.1, (some p.attempt, p.weight * tail.1) :: tail.2)

private def collect (start prior : Nat) (pending : List Pending) :
    List (Distribution A) → Nat × List (Option Nat × Nat)
  | [] => pending.foldl restore (1, [(none, prior)])
  | d :: ds =>
    let all := total d
    let lost := misses hit d
    collect (start+1) (prior * lost) (⟨start, prior * (all - lost), all⟩ :: pending) ds

private def buildTR (start prior : Nat) (ds : List (Distribution A)) :=
  collect hit start prior [] ds

@[csimp] private theorem build_eq : @build = @buildTR := by
  funext A hit start prior ds
  suffices ∀ pending, collect hit start prior pending ds =
      pending.foldl restore (build hit start prior ds) from (this []).symm
  induction ds generalizing start prior with
  | nil => intro pending; rfl
  | cons d ds ih =>
    intro pending
    have hits : total d - misses hit d = d.matchingTickets hit := by
      have eq : d.matchingTickets hit + misses hit d = total d :=
        d.matchingTickets_add_complement hit
      omega
    rw [collect, hits, ih, List.foldl_cons, build]
    rfl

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
    rw [Distribution.matchingTickets_add_complement,Nat.mul_assoc]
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
    Distribution.countTickets (build hit start prior ds).2 (unresolved deadline) =
      prior * ((ds.take n).map (misses hit)).prod * ((ds.drop n).map total).prod := by
  induction ds generalizing start prior with
  | nil => simp [build,Distribution.countTickets,unresolved]
  | cons d ds ih =>
    have consWeight (x : Option Nat × Nat) xs :
        Distribution.countTickets (x::xs) (unresolved deadline) =
          (if unresolved deadline x.1 then x.2 else 0) + Distribution.countTickets xs (unresolved deadline) := rfl
    simp only [build,consWeight,build_total,ih]
    by_cases later : deadline < start
    · simp only [show deadline+1-start = 0 by omega,
        show deadline+1-(start+1) = 0 by omega,show unresolved deadline (some start) = true by simp [unresolved,later],
        ite_true,List.take_zero,List.map_nil,List.prod_nil,Nat.mul_one,List.drop_zero,
        List.map_cons,List.prod_cons]
      rw [← Nat.add_mul,← Nat.mul_add]
      unfold misses
      rw [Distribution.matchingTickets_add_complement,Nat.mul_assoc]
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

/-- Probability of a first hit by the given attempt, using only the requested prefix.
Compiled evaluation stops once no positive-weight run can miss every draw. -/
def probabilityBy (ds : List (Distribution A)) (deadline : Nat) : Rat :=
  let early := ds.take deadline
  let all := (early.map total).prod
  let failed := (early.map (misses hit)).prod
  ((all - failed : Nat) : Rat) / (all : Rat)

private def hitRatio (all failed : Nat) : Rat :=
  ((all - failed : Nat) : Rat) / (all : Rat)

private def prefixChance (all failed : Nat) : Nat → List (Distribution A) → Rat
  | 0, _ | _, [] => hitRatio all failed
  | n+1, d :: ds =>
    let remaining := failed * misses hit d
    if remaining = 0 then 1 else prefixChance (all * total d) remaining n ds

private theorem prefixChance_eq (all failed n : Nat) (ds : List (Distribution A))
    (pos : 0 < all) :
    prefixChance hit all failed n ds =
      hitRatio (all * ((ds.take n).map total).prod)
        (failed * ((ds.take n).map (misses hit)).prod) := by
  induction n generalizing all failed ds with
  | zero => simp [prefixChance]
  | succ n ih =>
    cases ds with
    | nil => simp [prefixChance]
    | cons d ds =>
      simp only [prefixChance, List.take_succ_cons, List.map_cons, List.prod_cons, ← Nat.mul_assoc]
      split
      · rename_i done
        rw [done, Nat.zero_mul, hitRatio, Nat.sub_zero]
        have p := Nat.mul_pos (Nat.mul_pos pos d.positive) (total_pos (ds.take n))
        have nz : ((all * total d * ((ds.take n).map total).prod : Nat) : Rat) ≠ 0 := by
          exact fun h => Nat.ne_of_gt p (Rat.natCast_eq_zero_iff.mp h)
        rw [← Rat.mul_div_cancel (a := 1) nz, Rat.one_mul]
      · exact ih _ _ _ (Nat.mul_pos pos d.positive)

private def probabilityByTR (ds : List (Distribution A)) (deadline : Nat) : Rat :=
  prefixChance hit 1 1 deadline ds

@[csimp] private theorem probabilityBy_fast : @probabilityBy = @probabilityByTR := by
  funext A hit ds deadline
  simp [probabilityByTR, prefixChance_eq hit 1 1 deadline ds (by decide), probabilityBy, hitRatio]

private theorem prefixMass (ds : List (Distribution A)) (deadline : Nat) :
    ((draw hit ds).entries.map Prod.snd).sum =
      ((ds.take deadline).map total).prod * ((ds.drop deadline).map total).prod := by
  rw [← List.prod_append,← List.map_append,List.take_append_drop]
  exact draw_total hit ds

private theorem missMass (ds : List (Distribution A)) (deadline : Nat) :
    (draw hit ds).matchingTickets (unresolved deadline) =
      ((ds.take deadline).map (misses hit)).prod * ((ds.drop deadline).map total).prod := by
  simpa only [draw,Distribution.matchingTickets,Nat.add_sub_cancel,Nat.one_mul] using
    build_tail hit 1 1 deadline ds

theorem probabilityBy_eq (ds : List (Distribution A)) (deadline : Nat) :
    probabilityBy hit ds deadline =
      (draw hit ds).probability (fun out => !unresolved deadline out) := by
  let d := draw hit ds
  have split := d.matchingTickets_add_complement (unresolved deadline)
  rw [prefixMass hit ds deadline,missMass] at split
  rw [Distribution.probability_eq_tickets]
  change _ = (d.matchingTickets (fun out => !unresolved deadline out) : Rat) /
    ((d.entries.map Prod.snd).sum : Rat)
  rw [prefixMass hit ds deadline,Nat.eq_sub_of_add_eq' split]
  unfold probabilityBy
  dsimp only
  rw [← Nat.sub_mul]
  exact (ratio_cancel _ (total_pos _) (total_pos _)).symm

private theorem missRatio (ds : List (Distribution A)) (deadline : Nat) :
    1 - probabilityBy hit ds deadline =
      (((ds.take deadline).map (misses hit)).prod : Rat) / ((ds.take deadline).map total).prod := by
  let d := draw hit ds
  rw [probabilityBy_eq,← d.probability_add_complement (unresolved deadline),Rat.add_sub_cancel,
    Distribution.probability_eq_tickets,prefixMass hit ds deadline,missMass]
  exact ratio_cancel _ (total_pos _) (total_pos _)

/-- Missing through the next n+1 attempts requires a miss on the first draw
and misses through the next n tables conditional on that first miss. -/
theorem probabilityBy_miss_cons (d : Distribution A) (ds : List (Distribution A)) (n : Nat) :
    1 - probabilityBy hit (d :: ds) (n+1) =
      d.probability (fun a => !hit a) * (1 - probabilityBy hit ds n) := by
  rw [missRatio,missRatio,Distribution.probability_eq_tickets]
  simp only [List.take_succ_cons,List.map_cons,List.prod_cons,Rat.natCast_mul]
  simp only [Rat.div_def,Rat.inv_mul_rev,misses,total,Distribution.totalWeight]
  grind

/-- First attempt by which every positive-weight run has succeeded. -/
def guarantee : List (Distribution A) → Option Nat
  | [] => none
  | d :: ds => if misses hit d = 0 then some 1 else (guarantee ds).map (· + 1)

private def firstCertain (done : Nat) : List (Distribution A) → Option Nat
  | [] => none
  | d :: ds => if misses hit d = 0 then some (done+1) else firstCertain (done+1) ds

private def guaranteeTR := firstCertain hit 0

@[csimp] private theorem guarantee_eq : @guarantee = @guaranteeTR := by
  funext A hit ds
  suffices ∀ done, firstCertain hit done ds = (guarantee hit ds).map (done + ·) by
    simpa [guaranteeTR] using (this 0).symm
  induction ds with
  | nil => intro done; rfl
  | cons d ds ih =>
    intro done
    rw [firstCertain, guarantee]
    split
    · rfl
    · rw [ih]
      cases guarantee hit ds <;> simp <;> omega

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

end Gamelib.FirstHit
