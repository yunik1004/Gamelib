import Gamelib.Core.Probability
import Gamelib.Core.Foundation
import Gamelib.Core.Threshold
import Gamelib.Core.Grouping

namespace Gamelib.Disclosure

section Output

variable {S T P V : Type}

/-- Two scenarios that the permitted history cannot distinguish at this step. -/
structure Leak (T S : Type) where
  before : List T
  step : T
  left : S
  right : S
  deriving Repr, DecidableEq

variable (permit : T → S → P) (output : T → S → V) (cases : List S)

/-- At each checkpoint, equal permitted histories imply equal current outputs. -/
def Safe (steps : List T) : Prop :=
  ∀ pre t post, steps = pre ++ t :: post →
    ∀ x ∈ cases, ∀ y ∈ cases,
      (∀ u ∈ t :: pre, permit u x = permit u y) → output t x = output t y

/-- A renderer that only receives permitted data works for any scenario list. -/
theorem safe_render (render : T → P → V) (steps : List T) :
    Safe permit (fun t s => render t (permit t s)) cases steps := by
  intro pre t post _ x _ y _ same
  exact congrArg (render t) (same t (by simp))

/-- A successful check covers all earlier outputs for scenarios whose
permitted histories still agree at the end of the checked sequence. -/
theorem Safe.history {steps : List T} (safe : Safe permit output cases steps)
    {x y : S} (hx : x ∈ cases) (hy : y ∈ cases)
    (same : steps.map (fun t => permit t x) = steps.map (fun t => permit t y)) :
    steps.map (fun t => output t x) = steps.map (fun t => output t y) := by
  apply List.map_inj_left.mpr
  intro t mem
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp mem
  apply safe pre t post eq x hx y hy
  intro u seen
  apply List.map_inj_left.mp same
  rw [eq]
  rcases List.mem_cons.mp seen with rfl | earlier
  · simp
  · exact List.mem_append_left _ earlier

private def agrees (past : List T) (t : T) : Prop :=
  ∀ x ∈ cases, ∀ y ∈ cases,
    (∀ u ∈ t :: past, permit u x = permit u y) → output t x = output t y

private theorem safe_append (past : List T) (t : T) :
    Safe permit output cases (past ++ [t]) ↔
      Safe permit output cases past ∧ agrees permit output cases past t := by
  constructor
  · intro h
    refine ⟨?_,h past t [] rfl⟩
    intro pre u post eq
    exact h pre u (post ++ [t]) (by rw [eq,List.append_assoc]; rfl)
  · rintro ⟨prior,now⟩ pre u post eq
    have rev := List.reverse_reverse post
    cases h : post.reverse with
    | nil =>
      rw [h,List.reverse_nil] at rev
      subst post
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
      exact now
    | cons v vs =>
      rw [h,List.reverse_cons] at rev
      rw [← rev,← List.cons_append,← List.append_assoc] at eq
      exact prior pre u vs.reverse (List.append_singleton_inj.mp eq).1

variable [Ord P] [DecidableEq V]

private def scan (past : List T) : List T → Option (Leak T S)
  | [] => none
  | t :: ts =>
    match keyConflict? (fun s => (t :: past).map (fun u => permit u s)) (output t) cases with
    | some (x,y) => some ⟨past.reverse,t,x,y⟩
    | none => scan (t :: past) ts

/-- Check the supplied order. Past disclosures remain available to the observer. -/
def firstLeak? (steps : List T) := scan permit output cases [] steps

variable [BEq P] [LawfulBEq P] [Std.TransOrd P] [Std.LawfulEqOrd P]

private theorem scan_spec (past steps : List T) (prior : Safe permit output cases past.reverse) :
    match scan permit output cases past steps with
    | none => Safe permit output cases (past.reverse ++ steps)
    | some w =>
      (∃ rest, past.reverse ++ steps = w.before ++ w.step :: rest) ∧
      Safe permit output cases w.before ∧ w.left ∈ cases ∧ w.right ∈ cases ∧
      (∀ u ∈ w.step :: w.before, permit u w.left = permit u w.right) ∧
      output w.step w.left ≠ output w.step w.right := by
  induction steps generalizing past with
  | nil => simpa [scan] using prior
  | cons t ts ih =>
    rw [scan]
    cases hit : keyConflict? (fun s => (t :: past).map (fun u => permit u s)) (output t) cases with
    | some pair =>
      obtain ⟨x,y⟩ := pair
      obtain ⟨hx,hy,equal,bad⟩ := keyConflict_some _ _ hit
      exact ⟨⟨ts,rfl⟩,prior,hx,hy,by simpa [List.map_inj_left] using equal,bad⟩
    | none =>
      have now : agrees permit output cases past.reverse t := by
        intro x hx y hy same
        apply (keyConflict_none _ _ _).mp hit x hx y hy
        exact List.map_inj_left.mpr (by simpa using same)
      have next : Safe permit output cases (t :: past).reverse := by
        rw [List.reverse_cons,safe_append]
        exact ⟨prior,now⟩
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih _ next

theorem firstLeak_some {steps : List T} {w : Leak T S}
    (hit : firstLeak? permit output cases steps = some w) :
    (∃ rest, steps = w.before ++ w.step :: rest) ∧
      Safe permit output cases w.before ∧ w.left ∈ cases ∧ w.right ∈ cases ∧
      (∀ u ∈ w.step :: w.before, permit u w.left = permit u w.right) ∧
      output w.step w.left ≠ output w.step w.right := by
  have spec := scan_spec permit output cases [] steps (by simp [Safe])
  unfold firstLeak? at hit
  rw [hit] at spec
  exact spec

theorem firstLeak_none_iff (steps : List T) :
    firstLeak? permit output cases steps = none ↔ Safe permit output cases steps := by
  constructor
  · intro clean
    have spec := scan_spec permit output cases [] steps (by simp [Safe])
    unfold firstLeak? at clean
    rw [clean] at spec
    exact spec
  · intro safe
    cases hit : firstLeak? permit output cases steps with
    | none => rfl
    | some w =>
      obtain ⟨⟨rest,eq⟩,_,left,right,agree,bad⟩ := firstLeak_some permit output cases hit
      exact (bad (safe _ _ rest eq _ left _ right agree)).elim

end Output

variable {S T P H : Type} [BEq P] [DecidableEq H]
variable (observe : T → S → P) (secret : S → H) (cases : List S)

private def history (steps : List T) (s : S) := steps.map fun t => observe t s

/-- Distinct secret values compatible with the observed history of one scenario. -/
def possible (steps : List T) (actual : S) : List H :=
  let key := history observe steps
  ((cases.filter (fun s => key s == key actual)).map secret).eraseDups

section Alternatives
variable [LawfulBEq P]

theorem mem_possible_iff (steps : List T) (actual : S) (h : H) :
    h ∈ possible observe secret cases steps actual ↔
      ∃ s ∈ cases, (∀ t ∈ steps, observe t s = observe t actual) ∧ secret s = h := by
  simp only [possible,history,List.mem_eraseDups,List.mem_map,List.mem_filter,
    beq_iff_eq,List.map_inj_left,and_assoc]

theorem possible_subset {early late : List T} (sub : early ⊆ late) (actual : S) :
    possible observe secret cases late actual ⊆ possible observe secret cases early actual := by
  intro h mem
  obtain ⟨s,inside,agree,eq⟩ := (mem_possible_iff _ _ _ _ _ _).mp mem
  exact (mem_possible_iff _ _ _ _ _ _).mpr ⟨s,inside,fun t m => agree t (sub m),eq⟩

/-- A safe output preserves every alternative that the permitted history leaves open. -/
theorem Safe.possible_subset {V : Type} [BEq V] [LawfulBEq V] (output : T → S → V)
    {steps : List T} (safe : Safe observe output cases steps) {actual : S} (ha : actual ∈ cases) :
    possible observe secret cases steps actual ⊆ possible output secret cases steps actual := by
  intro h mem
  obtain ⟨s,inside,agree,eq⟩ := (mem_possible_iff _ _ _ _ _ _).mp mem
  have shown := Safe.history observe output cases safe inside ha (List.map_inj_left.mpr agree)
  exact (mem_possible_iff _ _ _ _ _ _).mpr ⟨s,inside,List.map_inj_left.mp shown,eq⟩

variable [Ord P]

private def below (steps : List T) (minimum : Nat) : Option S :=
  let key := history observe steps
  let sizes := (groupByKey key cases).map fun _ group => (group.map secret).eraseDups.length
  cases.find? fun s => sizes.getD (key s) 0 < minimum

/-- Find the shortest prefix leaving fewer than the requested number of distinct
secrets in some scenario. A prefix of length zero uses no observations. -/
def firstBelow? (steps : List T) (minimum : Nat) : Option (Nat × S) :=
  Threshold.findWith? (fun n => below observe secret cases (steps.take n) minimum) steps.length

variable [Std.TransOrd P] [Std.LawfulEqOrd P]

private theorem below_eq (steps : List T) (minimum : Nat) :
    below observe secret cases steps minimum =
      cases.find? (fun s => (possible observe secret cases steps s).length < minimum) := by
  unfold below
  dsimp only
  congr 1
  funext s
  unfold possible
  dsimp only
  simp only [Std.TreeMap.getElem?_map,← groupByKey_lookup (history observe steps) cases,
    Std.TreeMap.getD_eq_getD_getElem?]
  cases (groupByKey (history observe steps) cases)[history observe steps s]? <;> rfl

theorem firstBelow_spec (steps : List T) (minimum : Nat) :
    let fails := fun n s => s ∈ cases ∧ (possible observe secret cases (steps.take n) s).length < minimum
    match firstBelow? observe secret cases steps minimum with
    | none => ∀ n, n ≤ steps.length → ¬ ∃ s, fails n s
    | some (n,s) => fails n s ∧ n ≤ steps.length ∧ ∀ k, (∃ x, fails k x) → n ≤ k := by
  unfold firstBelow?
  apply Threshold.findWith_valid
  · intro n
    rw [below_eq]
    split
    · rename_i miss
      intro s bad
      exact List.find?_eq_none.mp miss s bad.1 (decide_eq_true bad.2)
    · rename_i s hit
      have yes := List.find?_some hit
      exact ⟨List.mem_of_find?_eq_some hit,of_decide_eq_true yes⟩
  · intro a b s bad le
    have sub : steps.take a ⊆ steps.take b := by
      simpa [List.take_take,Nat.min_eq_left le] using List.take_subset a (steps.take b)
    have nd : (possible observe secret cases (steps.take b) s).Nodup := eraseDups_nodup _
    exact ⟨bad.1,Nat.lt_of_le_of_lt
      (nd.length_le_of_subset (possible_subset observe secret cases sub s)) bad.2⟩

theorem firstBelow_none_iff (steps : List T) (minimum : Nat) :
    firstBelow? observe secret cases steps minimum = none ↔
      ∀ s ∈ cases, minimum ≤ (possible observe secret cases steps s).length := by
  have spec := firstBelow_spec observe secret cases steps minimum
  cases hit : firstBelow? observe secret cases steps minimum with
  | none =>
    rw [hit] at spec
    refine iff_of_true rfl fun s mem => Nat.le_of_not_lt fun bad => ?_
    exact spec steps.length (Nat.le_refl _) ⟨s,mem,by simpa using bad⟩
  | some pair =>
    obtain ⟨n,s⟩ := pair
    rw [hit] at spec
    obtain ⟨⟨mem,bad⟩,_,_⟩ := spec
    refine iff_of_false (by simp) fun enough => ?_
    have nd : (possible observe secret cases steps s).Nodup := eraseDups_nodup _
    exact Nat.not_lt_of_le (Nat.le_trans (enough s mem) (nd.length_le_of_subset
      (possible_subset observe secret cases (List.take_subset n steps) s))) bad

theorem Safe.firstBelow_none {V : Type} [BEq V] [LawfulBEq V] [Ord V]
    [Std.TransOrd V] [Std.LawfulEqOrd V] (output : T → S → V) {steps : List T}
    (safe : Safe observe output cases steps) {minimum : Nat}
    (enough : firstBelow? observe secret cases steps minimum = none) :
    firstBelow? output secret cases steps minimum = none := by
  apply (firstBelow_none_iff output secret cases steps minimum).mpr
  intro s mem
  have nd : (possible observe secret cases steps s).Nodup := eraseDups_nodup _
  exact Nat.le_trans ((firstBelow_none_iff observe secret cases steps minimum).mp enough s mem)
    (nd.length_le_of_subset (Safe.possible_subset observe secret cases output safe mem))

end Alternatives

section Weighted

variable (prior : Distribution S)

/-- Condition on all observations, then merge scenarios with the same secret.
A history of zero prior probability has no posterior. -/
def posterior (steps : List T) (actual : S) : Option (Distribution H) :=
  (prior.given (fun s => history observe steps s == history observe steps actual)).map
    fun d => (d.map secret).compact

theorem posterior_isSome (steps : List T) (actual : S) :
    (posterior observe secret prior steps actual).isSome ↔
      0 < prior.probability (fun s =>
        steps.map (fun t => observe t s) == steps.map (fun t => observe t actual)) := by
  rw [posterior,Option.isSome_map]
  exact Distribution.given_isSome _ _

theorem posterior_probability {steps : List T} {actual : S} {d : Distribution H}
    (hit : posterior observe secret prior steps actual = some d) (test : H → Bool) :
    let same := fun s => steps.map (fun t => observe t s) == steps.map (fun t => observe t actual)
    d.probability test =
      (prior.probability fun s => same s && test (secret s)) / prior.probability same := by
  obtain ⟨selected,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [Distribution.probability_compact]
  exact (Distribution.expectation_map selected secret _).trans
    (Distribution.probability_given ok (fun s => test (secret s)))

inductive Risk (H : Type) where
  | impossible
  | above (value : H) (probability : Rat)
  deriving Repr, DecidableEq

private def assess (limit : Rat) : Option (Distribution H) → Option (Risk H)
  | none => some .impossible
  | some d =>
    let total := (d.entries.map Prod.snd).sum
    d.entries.findSome? fun (h,n) =>
      let p := (n : Rat) / total
      if limit < p then some (.above h p) else none

private def risk (steps : List T) (actual : S) (limit : Rat) :=
  assess limit (posterior observe secret prior steps actual)

private def firstPrefix {R : Type} (steps : List T) (check : List T → Option R) :=
  (List.range (steps.length+1)).findSome? fun n => (check (steps.take n)).map (n,·)

private theorem firstPrefix_spec {R : Type} (steps : List T) (check : List T → Option R)
    (ok : List T → Prop) (reports : List T → R → Prop)
    (valid : ∀ pre, match check pre with
      | none => ok pre
      | some r => reports pre r) :
    match firstPrefix steps check with
    | none => ∀ n ≤ steps.length, ok (steps.take n)
    | some (n,r) => n ≤ steps.length ∧ reports (steps.take n) r ∧
        ∀ k < n, ok (steps.take k) := by
  let probe := fun n => (check (steps.take n)).map (n,·)
  have safe (n) (miss : probe n = none) : ok (steps.take n) := by
    have spec := valid (steps.take n)
    rw [Option.map_eq_none_iff.mp miss] at spec
    exact spec
  unfold firstPrefix
  cases hit : (List.range (steps.length+1)).findSome? probe with
  | none =>
    intro n le
    exact safe n (List.findSome?_eq_none_iff.mp hit n (List.mem_range.mpr (by omega)))
  | some pair =>
    obtain ⟨front,n,back,order,yes,earlier⟩ := List.findSome?_eq_some_iff.mp hit
    obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp yes
    have bound : n ≤ steps.length := Nat.le_of_lt_succ (List.mem_range.mp (by rw [order]; simp))
    have spec := valid (steps.take n)
    rw [found] at spec
    refine ⟨bound,spec,?_⟩
    intro k lt
    apply safe k
    apply earlier
    have mem : k ∈ List.range (steps.length+1) := List.mem_range.mpr (by omega)
    rw [order,List.mem_append] at mem
    apply mem.resolve_right
    have sorted := List.pairwise_lt_range (n := steps.length+1)
    rw [order,List.pairwise_append] at sorted
    intro tail
    rcases List.mem_cons.mp tail with rfl | later
    · omega
    · exact Nat.lt_asymm lt ((List.pairwise_cons.mp sorted.2.1).1 k later)

/-- Include the prior at prefix zero. Conditional probabilities need not be monotone. -/
def firstRisk? (steps : List T) (actual : S) (limit : Rat) : Option (Nat × Risk H) :=
  firstPrefix steps (fun pre => risk observe secret prior pre actual limit)

/-- Every supported secret is at or below the inclusive limit. -/
def Within (steps : List T) (actual : S) (limit : Rat) : Prop :=
  ∃ d, posterior observe secret prior steps actual = some d ∧
    ∀ e ∈ d.entries, d.probability (· == e.1) ≤ limit

def Reports (steps : List T) (actual : S) (limit : Rat) : Risk H → Prop
  | .impossible => posterior observe secret prior steps actual = none
  | .above h p => ∃ d, posterior observe secret prior steps actual = some d ∧
      h ∈ d.entries.map Prod.fst ∧ d.probability (· == h) = p ∧ limit < p

private theorem risk_spec (steps : List T) (actual : S) (limit : Rat) :
    match risk observe secret prior steps actual limit with
    | none => Within observe secret prior steps actual limit
    | some r => Reports observe secret prior steps actual limit r := by
  unfold risk
  cases hit : posterior observe secret prior steps actual with
  | none => exact hit
  | some d =>
    have unique : (d.entries.map Prod.fst).Nodup := by
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact Distribution.compact_nodup _
    rw [assess]
    dsimp only
    generalize eq : List.findSome? _ _ = result
    cases result with
    | none =>
      refine ⟨d,hit,?_⟩
      rintro ⟨h,n⟩ mem
      have no := List.findSome?_eq_none_iff.mp eq _ mem
      rw [Distribution.probability_entry d unique mem]
      simpa [Rat.not_lt] using no
    | some r =>
      obtain ⟨front,⟨h,n⟩,back,order,yes,_⟩ := List.findSome?_eq_some_iff.mp eq
      have mem : (h,n) ∈ d.entries := by simp [order]
      dsimp only at yes
      split at yes
      · cases yes
        exact ⟨d,hit,List.mem_map_of_mem mem,Distribution.probability_entry d unique mem,by assumption⟩
      · contradiction

theorem firstRisk_spec (steps : List T) (actual : S) (limit : Rat) :
    match firstRisk? observe secret prior steps actual limit with
    | none => ∀ n ≤ steps.length, Within observe secret prior (steps.take n) actual limit
    | some (n,r) =>
      n ≤ steps.length ∧ Reports observe secret prior (steps.take n) actual limit r ∧
      ∀ k < n, Within observe secret prior (steps.take k) actual limit := by
  have result := firstPrefix_spec steps (fun pre => risk observe secret prior pre actual limit)
    (fun pre => Within observe secret prior pre actual limit)
    (fun pre => Reports observe secret prior pre actual limit)
    (fun pre => by
      have spec := risk_spec observe secret prior pre actual limit
      cases h : risk observe secret prior pre actual limit <;> rw [h] at spec <;> exact spec)
  unfold firstRisk?
  cases h : firstPrefix steps (fun pre => risk observe secret prior pre actual limit) <;>
    rw [h] at result <;> exact result

private def assessGroup (limit : Rat) (rows : List (S × Nat)) : Option (Risk H) :=
  let selected : Option (Distribution S) :=
    if h : 0 < (rows.map Prod.snd).sum then some ⟨rows,h⟩ else none
  assess limit (selected.map fun d => (d.map secret).compact)

structure Exposure (S H : Type) where
  scenario : S
  guess : H
  probability : Rat
  deriving Repr, DecidableEq

variable [Ord P]

private def across (steps : List T) (limit : Rat) : Option (Exposure S H) :=
  let key := fun e : S × Nat => history observe steps e.1
  let table := (groupByKey key prior.entries).map fun _ rows => assessGroup secret limit rows
  prior.entries.findSome? fun e =>
    if e.2 = 0 then none else
    match table.getD (key e) (some .impossible) with
    | some (.above h p) => some ⟨e.1,h,p⟩
    | _ => none

/-- Earliest prefix where any positive-weight scenario exceeds the inclusive
limit. At a tie, use the first such scenario in the original table. -/
def firstExposure? (steps : List T) (limit : Rat) :=
  firstPrefix steps (fun pre => across observe secret prior pre limit)

variable [LawfulBEq P] [Std.TransOrd P] [Std.LawfulEqOrd P]

private theorem across_eq (steps : List T) (limit : Rat) :
    across observe secret prior steps limit =
      prior.entries.findSome? fun e =>
        if e.2 = 0 then none else
        match risk observe secret prior steps e.1 limit with
        | some (.above h p) => some ⟨e.1,h,p⟩
        | _ => none := by
  unfold across
  dsimp only
  congr 1
  funext e
  let key := fun e : S × Nat => history observe steps e.1
  have eq : ((groupByKey key prior.entries).map fun _ xs => assessGroup secret limit xs).getD
      (key e) (some .impossible) = risk observe secret prior steps e.1 limit := by
    rw [Std.TreeMap.getD_map]
    have same : risk observe secret prior steps e.1 limit =
        assessGroup secret limit ((groupByKey key prior.entries).getD (key e) []) := by
      rw [groupByKey_lookup]
      rfl
    rw [same,Std.TreeMap.getD_eq_getD_getElem?]
    cases (groupByKey key prior.entries)[key e]? <;> rfl
  rw [eq]

private theorem possible_history (steps : List T) {e : S × Nat}
    (mem : e ∈ prior.entries) (pos : e.2 ≠ 0) :
    posterior observe secret prior steps e.1 ≠ none := by
  let same := fun x : S × Nat => history observe steps x.1 == history observe steps e.1
  have inside : e ∈ prior.entries.filter same := List.mem_filter.mpr ⟨mem,by simp [same]⟩
  have positive : 0 < ((prior.entries.filter same).map Prod.snd).sum := by
    obtain ⟨xs,ys,split⟩ := List.mem_iff_append.mp inside
    rw [split,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  unfold posterior Distribution.given
  dsimp only
  rw [dite_eq_left positive]
  simp

/-- Every positive-weight row respects the bound at this checkpoint. -/
def AllWithin (steps : List T) (limit : Rat) : Prop :=
  ∀ e ∈ prior.entries, 0 < e.2 → Within observe secret prior steps e.1 limit

def Exposed (steps : List T) (limit : Rat) (w : Exposure S H) : Prop :=
  (∃ n, (w.scenario,n) ∈ prior.entries ∧ 0 < n) ∧
    Reports observe secret prior steps w.scenario limit (.above w.guess w.probability)

private theorem across_spec (steps : List T) (limit : Rat) :
    match across observe secret prior steps limit with
    | none => AllWithin observe secret prior steps limit
    | some w => Exposed observe secret prior steps limit w := by
  rw [across_eq]
  generalize eq : List.findSome? _ _ = result
  cases result with
  | none =>
    intro e mem pos
    have miss := List.findSome?_eq_none_iff.mp eq e mem
    have spec := risk_spec observe secret prior steps e.1 limit
    rw [ite_eq_right (Nat.ne_of_gt pos)] at miss
    cases h : risk observe secret prior steps e.1 limit with
    | none =>
      rw [h] at spec
      exact spec
    | some issue =>
      rw [h] at spec miss
      cases issue with
      | impossible =>
        exact (possible_history observe secret prior steps mem (Nat.ne_of_gt pos) spec).elim
      | above => contradiction
  | some w =>
    obtain ⟨front,e,back,order,yes,_⟩ := List.findSome?_eq_some_iff.mp eq
    have mem : e ∈ prior.entries := by simp [order]
    have spec := risk_spec observe secret prior steps e.1 limit
    split at yes
    · contradiction
    · rename_i pos
      cases h : risk observe secret prior steps e.1 limit with
      | none => rw [h] at yes; contradiction
      | some issue =>
        rw [h] at spec yes
        cases issue with
        | impossible => contradiction
        | above =>
          cases yes
          exact ⟨⟨e.2,mem,Nat.pos_of_ne_zero pos⟩,spec⟩

theorem firstExposure_spec (steps : List T) (limit : Rat) :
    match firstExposure? observe secret prior steps limit with
    | none => ∀ n ≤ steps.length, AllWithin observe secret prior (steps.take n) limit
    | some (n,w) =>
      n ≤ steps.length ∧ Exposed observe secret prior (steps.take n) limit w ∧
      ∀ k < n, AllWithin observe secret prior (steps.take k) limit := by
  have result := firstPrefix_spec steps (fun pre => across observe secret prior pre limit)
    (fun pre => AllWithin observe secret prior pre limit)
    (fun pre => Exposed observe secret prior pre limit)
    (fun pre => by
      have spec := across_spec observe secret prior pre limit
      cases h : across observe secret prior pre limit <;> rw [h] at spec <;> exact spec)
  unfold firstExposure?
  cases h : firstPrefix steps (fun pre => across observe secret prior pre limit) <;>
    rw [h] at result <;> exact result

end Weighted
end Gamelib.Disclosure
