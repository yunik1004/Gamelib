import Gamelib.Verification.Disclosure.Output
import Gamelib.Verification.Disclosure.Observations
import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Grouping.Ordered
import Gamelib.Core.Threshold.Witness

/-! Find the shortest clue prefix that leaves too few possible secrets. -/

namespace Gamelib.Disclosure

variable {S T P H : Type} [BEq P] [DecidableEq H]
variable (observe : T → S → P) (secret : S → H) (cases : List S)

variable [LawfulBEq P]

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
  let key := observations observe steps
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
  simp only [sameHistory_eq]
  simp only [Std.TreeMap.getElem?_map,← groupByKey_lookup (observations observe steps) cases,
    Std.TreeMap.getD_eq_getD_getElem?]
  cases (groupByKey (observations observe steps) cases)[observations observe steps s]? <;> rfl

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

end Gamelib.Disclosure
