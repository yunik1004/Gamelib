import Gamelib.Verification.Disclosure.Alternatives
import Gamelib.Verification.Disclosure.Posterior
import Gamelib.Core.Probability.Rates
import Gamelib.Core.Grouping.Ordered
import Gamelib.Core.NatRange

/-! Check posterior risk along one observation path or across all supported scenarios. -/

namespace Gamelib.Disclosure

variable {S T P H : Type} [BEq P] [DecidableEq H]
variable (observe : T → S → P) (secret : S → H) (cases : List S)

variable (prior : Distribution S)

inductive Risk (H : Type) where
  | impossible
  | above (value : H) (probability : Rat)
  deriving Repr, DecidableEq

private def assess (limit : Rat) : Option (Distribution H) → Option (Risk H)
  | none => some .impossible
  | some d =>
    let total := Distribution.totalWeight d.entries
    d.entries.findSome? fun (h,n) =>
      let p := (n : Rat) / total
      if limit < p then some (.above h p) else none

private def risk (steps : List T) (actual : S) (limit : Rat) :=
  assess limit (posterior observe secret prior steps actual)

private def firstPrefix {R : Type} (steps : List T) (check : List T → Option R) :=
  NatRange.findSome? (fun n => (check (steps.take n)).map (n,·)) 0 (steps.length+1)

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
  rw [firstPrefix,NatRange.findSome_eq,← List.range_eq_range']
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
      simp [Rat.not_lt] at no
      exact no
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
  let selected := Distribution.ofEntries? rows
  assess limit (selected.map fun d => (d.map secret).compact)

structure Exposure (S H : Type) where
  scenario : S
  guess : H
  probability : Rat
  deriving Repr, DecidableEq

variable [Ord P]

private def across (steps : List T) (limit : Rat) : Option (Exposure S H) :=
  let key := fun e : S × Nat => observations observe steps e.1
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
  let key := fun e : S × Nat => observations observe steps e.1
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
  let same := fun x : S × Nat => observations observe steps x.1 == observations observe steps e.1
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

end Gamelib.Disclosure
