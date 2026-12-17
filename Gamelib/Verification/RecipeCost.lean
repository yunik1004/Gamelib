import Gamelib.Core.Foundation.Sum
import Gamelib.Verification.Production.Planning

namespace Gamelib.Exchange

variable {K : Type} (cost : Exchange K → Nat)

/-- Additive cost of a sequence, such as elapsed ticks for sequential crafting. -/
def totalCost (steps : List (Exchange K)) : Nat := (steps.map cost).sum

private def totalCostTR (steps : List (Exchange K)) := sumBy cost steps

@[csimp] private theorem totalCost_fast : @totalCost = @totalCostTR := rfl

-- None is reserved for the budget. A recipe can spend it but never replenish it.
private def tag (xs : List (K × Nat)) := xs.map fun (k,n) => (some k,n)

private def charge (e : Exchange K) : Exchange (Option K) :=
  ⟨(none,cost e) :: tag e.costs,tag e.outputs⟩

private def untag (xs : List (Option K × Nat)) :=
  xs.filterMap fun (k,n) => k.map (·,n)

private def decode (e : Exchange (Option K)) : Exchange K :=
  ⟨untag e.costs,untag e.outputs⟩

private theorem untag_tag (xs : List (K × Nat)) : untag (tag xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [untag,tag] at ih ⊢; exact ih

private theorem decode_charge (e : Exchange K) : decode (charge cost e) = e := by
  change Exchange.mk (untag (tag e.costs)) (untag (tag e.outputs)) = e
  rw [untag_tag,untag_tag]

variable [DecidableEq K]

private theorem amount_tag (xs : List (K × Nat)) (k : K) :
    amount (tag xs) (some k) = amount xs k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1 = k <;> simp [amount,tag,h] at ih ⊢ <;> exact ih

private theorem amount_none (xs : List (K × Nat)) : amount (tag xs) none = 0 :=
  by
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [amount,tag] using ih

private theorem need_some (goal : List (K × Nat)) (steps : List (Exchange K)) (k : K) :
    requiredFor (tag goal) (steps.map (charge cost)) (some k) = requiredFor goal steps k := by
  induction steps with
  | nil => simp [requiredFor,required,amount_tag]
  | cons e es ih =>
    have paid : amount (charge cost e).costs (some k) = amount e.costs k := by
      simpa [charge,amount] using amount_tag e.costs k
    simp only [requiredFor,List.map_cons,List.cons_append,required] at ih ⊢
    rw [paid,ih,show (charge cost e).outputs = tag e.outputs from rfl,amount_tag]

private theorem need_none (goal : List (K × Nat)) (steps : List (Exchange K)) :
    requiredFor (tag goal) (steps.map (charge cost)) none = totalCost cost steps := by
  induction steps with
  | nil => simp [requiredFor,required,amount_none,totalCost]
  | cons e es ih =>
    have paid : amount (charge cost e).costs none = cost e := by
      have zero := amount_none e.costs
      simp [charge,amount] at zero ⊢
      exact zero
    simp only [requiredFor,List.map_cons,List.cons_append,required] at ih ⊢
    rw [paid,ih,show (charge cost e).outputs = tag e.outputs from rfl,amount_none]
    simp [totalCost]

variable (rules : List (Exchange K)) (initial : Stock K) (goal : List (K × Nat))

private def withBudget (budget : Nat) : Stock (Option K)
  | none => budget
  | some k => initial k

private theorem encode (budget : Nat) {steps : List (Exchange K)}
    (good : Produces rules initial goal steps) (le : totalCost cost steps ≤ budget) :
    Produces (rules.map (charge cost)) (withBudget initial budget) (tag goal)
      (steps.map (charge cost)) := by
  refine ⟨List.map_subset _ good.1,(requiredFor_iff ..).mp ?_⟩
  intro k
  cases k with
  | none => rw [need_none]; exact le
  | some k => rw [need_some]; exact (requiredFor_iff ..).mpr good.2 k

private theorem restore (budget : Nat) {steps : List (Exchange (Option K))}
    (good : Produces (rules.map (charge cost)) (withBudget initial budget) (tag goal) steps) :
    Produces rules initial goal (steps.map decode) ∧ totalCost cost (steps.map decode) ≤ budget := by
  have back (e) (h : e ∈ steps) : decode e ∈ rules ∧ charge cost (decode e) = e := by
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp (good.1 h)
    rw [decode_charge]
    exact ⟨m,rfl⟩
  have roundtrip : (steps.map decode).map (charge cost) = steps := by
    rw [List.map_map]
    exact List.map_congr_left (fun e h => (back e h).2) |>.trans (List.map_id _)
  have need := (requiredFor_iff ..).mpr good.2
  refine ⟨⟨?_,(requiredFor_iff ..).mp ?_⟩,?_⟩
  · intro e h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    exact (back x m).1
  · intro k
    rw [← need_some cost,roundtrip]
    exact need (some k)
  · rw [← need_none cost goal,roundtrip]
    exact need none

/-- Find a shortest crafting sequence whose total cost stays within the budget. -/
def planWithin (rules : List (Exchange K)) (initial : Stock K) (goal : List (K × Nat))
    (cost : Exchange K → Nat) (budget limit : Nat) : RouteResult (Exchange K) :=
  match plan (rules.map (charge cost)) (withBudget initial budget) (tag goal) limit with
  | .found steps => .found (steps.map decode)
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

theorem planWithin_spec (budget limit : Nat) :
    RouteResult.Spec (fun steps => Produces rules initial goal steps ∧ totalCost cost steps ≤ budget)
      limit (planWithin rules initial goal cost budget limit) := by
  have spec := plan_spec (rules.map (charge cost)) (withBudget initial budget) (tag goal) limit
  unfold planWithin
  cases h : plan (rules.map (charge cost)) (withBudget initial budget) (tag goal) limit <;> rw [h] at spec
  · obtain ⟨good,len,short⟩ := spec
    refine ⟨restore cost rules initial goal budget good,by simpa using len,?_⟩
    rintro steps ⟨ok,le⟩
    simpa using short _ (encode cost rules initial goal budget ok le)
  · exact fun _ ok => spec _ (encode cost rules initial goal budget ok.1 ok.2)
  · intro steps ok
    simpa using spec _ (encode cost rules initial goal budget ok.1 ok.2)
  · trivial

private def budgetOnly (x : SupplyPlan (Option K)) :=
  x.fits (withBudget (fun _ => 0) (amount x.extra none))

private theorem budgetOnly_iff (x : SupplyPlan (Option K)) :
    budgetOnly x ↔ ∀ k, amount x.extra (some k) = 0 := by
  unfold budgetOnly SupplyPlan.fits
  rw [affordable_iff ⟨x.extra,[]⟩]
  constructor
  · exact fun h k => Nat.eq_zero_of_le_zero (h (some k))
  · intro h k
    cases k with
    | none => exact Nat.le_refl _
    | some k => rw [h]; exact Nat.zero_le _

omit [DecidableEq K] in
private theorem combine (budget : Nat) :
    (fun k => withBudget initial 0 k + withBudget (fun _ => 0) budget k) =
      withBudget initial budget := by
  funext k
  cases k <;> simp [withBudget]

/-- Minimize total cost among all sequences through the step limit. Ties have no
secondary ordering. A missing result excludes only sequences within the limit. -/
def leastCost (rules : List (Exchange K)) (initial : Stock K) (goal : List (K × Nat))
    (cost : Exchange K → Nat) (limit : Nat) : Option (List (Exchange K)) :=
  let grants := supplies (rules.map (charge cost)) (withBudget initial 0) (tag goal) limit
  (grants.find? budgetOnly).map (fun x => x.steps.map decode)

theorem leastCost_spec (limit : Nat) :
    match leastCost rules initial goal cost limit with
    | some steps => Produces rules initial goal steps ∧ steps.length ≤ limit ∧
        ∀ other, Produces rules initial goal other → other.length ≤ limit →
          totalCost cost steps ≤ totalCost cost other
    | none => ∀ steps, Produces rules initial goal steps → limit < steps.length := by
  unfold leastCost
  dsimp only
  cases h : List.find? _ _ with
  | none =>
    intro steps good
    apply Nat.lt_of_not_ge
    intro len
    have ok := encode cost rules initial goal _ good (Nat.le_refl _)
    rw [← combine] at ok
    obtain ⟨x,m,le⟩ := supplies_cover _ _ _ limit _ ok (by simpa using len)
    have hit := (budgetOnly_iff x).mpr fun k => Nat.eq_zero_of_le_zero (le (some k))
    have miss := List.find?_eq_none.mp h x m
    simp [hit] at miss
  | some x =>
    have mem := List.mem_of_find?_eq_some h
    have only := (budgetOnly_iff x).mp (List.find?_some h)
    obtain ⟨good,len⟩ := supplies_sound _ _ _ _ mem
    have extra : amount x.extra = withBudget (fun _ => 0) (amount x.extra none) := by
      funext k
      cases k with
      | none => rfl
      | some k => exact only k
    rw [extra,combine] at good
    obtain ⟨legal,paid⟩ := restore cost rules initial goal _ good
    refine ⟨legal,by simpa using len,?_⟩
    intro other ok bound
    apply Nat.le_trans paid
    apply Nat.le_of_not_gt
    intro cheaper
    have feasible := encode cost rules initial goal _ ok (Nat.le_refl _)
    rw [← combine] at feasible
    have le : ∀ k, withBudget (fun _ => 0) (totalCost cost other) k ≤ amount x.extra k := by
      intro k
      cases k with
      | none => exact Nat.le_of_lt cheaper
      | some k => exact Nat.zero_le _
    have eq := supplies_minimal _ _ _ _ mem _ le feasible (by simpa using bound)
    exact Nat.ne_of_lt cheaper (congrFun eq none)

omit [DecidableEq K] in
theorem totalCost_lower (minimum : Nat) (lower : ∀ e ∈ rules, minimum ≤ cost e)
    {steps : List (Exchange K)} (legal : steps ⊆ rules) :
    steps.length * minimum ≤ totalCost cost steps := by
  induction steps with
  | nil => simp [totalCost]
  | cons e es ih =>
    obtain ⟨mem,rest⟩ := List.cons_subset.mp legal
    simpa [totalCost,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (lower e mem) (ih rest)

/-- If even the lower bound for one more step meets the returned price, no longer
sequence can be cheaper. This also certifies any zero-cost solution. -/
theorem leastCost_global (limit minimum : Nat) {steps : List (Exchange K)}
    (found : leastCost rules initial goal cost limit = some steps)
    (lower : ∀ e ∈ rules, minimum ≤ cost e)
    (bound : totalCost cost steps ≤ (limit + 1) * minimum) :
    Produces rules initial goal steps ∧
      ∀ other, Produces rules initial goal other → totalCost cost steps ≤ totalCost cost other := by
  have spec := leastCost_spec cost rules initial goal limit
  rw [found] at spec
  refine ⟨spec.1,?_⟩
  intro other good
  by_cases short : other.length ≤ limit
  · exact spec.2.2 other good short
  · exact Nat.le_trans bound (Nat.le_trans
      (Nat.mul_le_mul_right minimum (Nat.lt_of_not_ge short))
      (totalCost_lower cost rules minimum lower good.1))

end Gamelib.Exchange
