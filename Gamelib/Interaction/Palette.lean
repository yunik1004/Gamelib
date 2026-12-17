import Gamelib.Core.Foundation.Sum
import Gamelib.Interaction.Palette.Basic
import Gamelib.Verification.Assignment.Basic
import Gamelib.Verification.Assignment.Isolation
import Gamelib.Verification.Assignment.Optimization.Minimum
import Gamelib.Verification.Repair.Rows

/-! Search for minimum-cost palettes and diagnose incompatible requirements. -/

namespace Gamelib
namespace Palette

variable {R : Type} (p : Palette R) [DecidableEq R]

private def strict (v : SRGB.Verdict) := v == .pass

section
variable (test : SRGB.Verdict → Bool)

private def accepts (x y : R × RGB) :=
  p.pairs.all fun (a,b,r) =>
    x.1 != a || y.1 != b || test (SRGB.contrast x.2 y.2 r p.iterations)

private def compatible (x y : R × RGB) := p.accepts test x y && p.accepts test y x

private def rows := p.roles.map fun a =>
  ((p.choices a).map (a,·)).filter fun x => p.accepts test x x

private theorem picks_iff (rs : List R) (xs : List (R × RGB)) :
    Assignment.Picks (rs.map fun a =>
      ((p.choices a).map (a,·)).filter fun x => p.accepts test x x) xs ↔
    xs.map Prod.fst = rs ∧ (∀ x ∈ xs, x.2 ∈ p.choices x.1) ∧ ∀ x ∈ xs, p.accepts test x x := by
  induction rs generalizing xs with
  | nil => cases xs <;> simp [Assignment.Picks]
  | cons a rs ih =>
    cases xs with
    | nil => simp [Assignment.Picks]
    | cons x xs =>
      obtain ⟨b,c⟩ := x
      simp only [List.map_cons,Assignment.Picks,ih]
      simp
      grind

private theorem accepts_iff (x y : R × RGB) :
    p.accepts test x y ↔ ∀ r, (x.1,y.1,r) ∈ p.pairs →
      test (SRGB.contrast x.2 y.2 r p.iterations) := by
  simp [accepts]
  grind

private theorem matches_iff (xs : List (R × RGB)) :
    Assignment.Valid (p.compatible test) (p.rows test) xs ↔ p.Matches test xs := by
  rw [Assignment.Valid,rows,picks_iff]
  constructor
  · rintro ⟨⟨order,allowed,self⟩,pw⟩
    have fw : xs.Pairwise (fun x y => p.accepts test x y) :=
      pw.imp fun h => (Bool.and_eq_true_iff.mp h).1
    have bw : xs.Pairwise (flip (fun x y => p.accepts test x y = true)) :=
      pw.imp fun h => (Bool.and_eq_true_iff.mp h).2
    exact ⟨order,allowed,fun x hx y hy => (p.accepts_iff test x y).mp
      (List.Pairwise.forall_of_forall_of_flip self fw bw hx hy)⟩
  · rintro ⟨order,allowed,all⟩
    have ok (x) (hx : x ∈ xs) (y) (hy : y ∈ xs) := (p.accepts_iff test x y).mpr (all x hx y hy)
    refine ⟨⟨order,allowed,fun x h => ok x h x h⟩,?_⟩
    exact List.pairwise_of_forall_mem_list fun x hx y hy =>
      Bool.and_eq_true_iff.mpr ⟨ok x hx y hy,ok y hy x hx⟩

end

private theorem valid_iff (xs : List (R × RGB)) :
    Assignment.Valid (p.compatible strict) (p.rows strict) xs ↔ p.Valid xs := by
  rw [matches_iff]
  simp [Matches,Valid,strict]

private def minimize (test : SRGB.Verdict → Bool) (price : R → RGB → Nat) :=
  Assignment.minimizeWith (p.compatible test) (p.rows test) []
    (.additive fun x => price x.1 x.2)

private theorem minimize_spec (test : SRGB.Verdict → Bool) (price : R → RGB → Nat) :
    match p.minimize test price with
    | none => ∀ xs, ¬ p.Matches test xs
    | some (xs,cost) => p.Matches test xs ∧ cost = totalPrice price xs ∧
        ∀ ys, p.Matches test ys → cost ≤ totalPrice price ys := by
  have spec := Assignment.minimizeWith_spec (p.compatible test) (p.rows test) []
    (.additive fun x => price x.1 x.2) (fun _ => true)
  unfold minimize
  cases h : Assignment.minimizeWith _ _ _ _ _ <;>
    rw [h] at spec <;> simpa [matches_iff,totalPrice,Assignment.Objective.additive] using spec

/-- Minimize the sum of the supplied prices for the selected role-color pairs.
Include a zero price for an unchanged color if it should be free. -/
def choose (price : R → RGB → Nat) : Option (List (R × RGB) × Nat) :=
  p.minimize strict price

theorem choose_spec (price : R → RGB → Nat) :
    let total := fun xs : List (R × RGB) => (xs.map fun x => price x.1 x.2).sum
    match p.choose price with
    | none => ∀ xs, ¬ p.Valid xs
    | some (xs,cost) =>
      p.Valid xs ∧ cost = total xs ∧ ∀ ys, p.Valid ys → cost ≤ total ys := by
  have spec := p.minimize_spec strict price
  unfold choose
  dsimp only
  cases h : p.minimize strict price <;>
    rw [h] at spec <;> simpa [Matches,Valid,strict,totalPrice] using spec

/-- Minimize the same prices as choose, allowing uncertain comparisons.
The resulting cost is a lower bound. The colors may still fail at higher precision. -/
def choosePlausible (price : R → RGB → Nat) : Option (List (R × RGB) × Nat) :=
  p.minimize plausible price

theorem choosePlausible_spec (price : R → RGB → Nat) :
    match p.choosePlausible price with
    | none => ∀ xs, ¬ p.Matches plausible xs
    | some (xs,cost) => p.Matches plausible xs ∧ cost = totalPrice price xs ∧
        ∀ ys, p.Matches plausible ys → cost ≤ totalPrice price ys :=
  p.minimize_spec plausible price

/-- Any definite optimum at higher precision lies between these two prices.
The assignments themselves may change, even when the prices coincide. -/
theorem choose_bounds (price : R → RGB → Nat) {lo hi best : List (R × RGB)}
    {lower upper cost n : Nat} (le : p.iterations ≤ n)
    (low : p.choosePlausible price = some (lo,lower)) (high : p.choose price = some (hi,upper))
    (found : ({p with iterations := n}).choose price = some (best,cost)) :
    lower ≤ cost ∧ cost ≤ upper := by
  have a := p.choosePlausible_spec price
  have b := p.choose_spec price
  have c := ({p with iterations := n}).choose_spec price
  rw [low] at a
  rw [high] at b
  rw [found] at c
  exact ⟨c.2.1.symm ▸ a.2.2 best (p.plausible_of_refinement le
    (({p with iterations := n}).valid_plausible c.1)),
    b.2.1.symm ▸ c.2.2 hi (p.valid_refines le b.1)⟩

/-- A definite selection, a candidate requiring more precision, or no affordable candidate. -/
inductive BudgetResult (Role : Type) where
  | within (colors : List (Role × RGB)) (cost : Nat)
  | uncertain (colors : List (Role × RGB)) (cost : Nat)
  | impossible
  deriving DecidableEq, Repr

/-- Prefer a definite pass within the inclusive budget. Only search unresolved
choices if no definite selection fits. Invalid comparisons cannot qualify. -/
def checkBudget (price : R → RGB → Nat) (budget : Nat) : BudgetResult R :=
  match (p.choose price).filter (fun x => x.2 ≤ budget) with
  | some (xs,cost) => .within xs cost
  | none =>
    match (p.choosePlausible price).filter (fun x => x.2 ≤ budget) with
    | some (xs,cost) => .uncertain xs cost
    | none => .impossible

private theorem filter_spec (test : SRGB.Verdict → Bool) (price : R → RGB → Nat) (budget : Nat) :
    match (p.minimize test price).filter (fun x => x.2 ≤ budget) with
    | some (xs,cost) => p.Matches test xs ∧ cost = totalPrice price xs ∧ cost ≤ budget ∧
        ∀ ys, p.Matches test ys → cost ≤ totalPrice price ys
    | none => ∀ xs, p.Matches test xs → budget < totalPrice price xs := by
  have spec := p.minimize_spec test price
  cases h : p.minimize test price with
  | none =>
    rw [h] at spec
    exact fun xs ok => False.elim (spec xs ok)
  | some pair =>
    obtain ⟨xs,cost⟩ := pair
    rw [h] at spec
    by_cases le : cost ≤ budget
    · simp only [Option.filter,decide_eq_true_eq,le,ite_true]
      exact ⟨spec.1,spec.2.1,trivial,spec.2.2⟩
    · simp only [Option.filter,decide_eq_true_eq,le,ite_false]
      exact fun ys ok => Nat.lt_of_lt_of_le (Nat.lt_of_not_le le) (spec.2.2 ys ok)

/-- Each returned price is minimal for its class. An uncertain result rules out
every definite assignment within budget at the current precision. -/
theorem checkBudget_spec (price : R → RGB → Nat) (budget : Nat) :
    match p.checkBudget price budget with
    | .within xs cost => p.Valid xs ∧ cost = totalPrice price xs ∧ cost ≤ budget ∧
        ∀ ys, p.Valid ys → cost ≤ totalPrice price ys
    | .uncertain xs cost => p.Matches plausible xs ∧ cost = totalPrice price xs ∧ cost ≤ budget ∧
        (∀ ys, p.Matches plausible ys → cost ≤ totalPrice price ys) ∧
        ∀ ys, p.Valid ys → budget < totalPrice price ys
    | .impossible => ∀ xs, p.Matches plausible xs → budget < totalPrice price xs := by
  have sure := p.filter_spec strict price budget
  have maybe := p.filter_spec plausible price budget
  unfold checkBudget choose choosePlausible
  cases found : (p.minimize strict price).filter (fun x => x.2 ≤ budget) with
  | some pair =>
    obtain ⟨xs,cost⟩ := pair
    rw [found] at sure
    simpa [Matches,strict,Valid] using sure
  | none =>
    rw [found] at sure
    cases candidate : (p.minimize plausible price).filter (fun x => x.2 ≤ budget) with
    | some pair =>
      obtain ⟨xs,cost⟩ := pair
      rw [candidate] at maybe
      exact ⟨maybe.1,maybe.2.1,maybe.2.2.1,maybe.2.2.2,by simpa [Matches,strict,Valid] using sure⟩
    | none =>
      rw [candidate] at maybe
      exact maybe

/-- A negative budget result excludes a definite solution at every higher precision. -/
theorem checkBudget_impossible {price : R → RGB → Nat} {budget n : Nat}
    (h : p.checkBudget price budget = .impossible) (le : p.iterations ≤ n)
    {xs : List (R × RGB)} (ok : ({p with iterations := n}).Valid xs) :
    budget < totalPrice price xs := by
  have spec := p.checkBudget_spec price budget
  rw [h] at spec
  exact spec xs (p.plausible_of_refinement le (({p with iterations := n}).valid_plausible ok))

private def retain (pref : R × Nat) : Assignment.Restriction (R × RGB) :=
  ⟨pref.2,fun x => x.2 == p.original pref.1⟩

/-- Roles whose assigned colors differ from the original palette. -/
def changed (xs : List (R × RGB)) :=
  (Assignment.unmet p.retain p.roles.zipIdx xs).map Prod.fst

/-- Charge once for each changed role, regardless of the number of comparisons. -/
def changeCost (cost : R → Nat) (xs : List (R × RGB)) :=
  sumBy cost (p.changed xs)

/-- Minimize the total cost of changing roles among definite contrast passes. -/
def repairWith (cost : R → Nat) : Option (List (R × RGB)) :=
  match Assignment.repair (p.compatible strict) p.retain (fun r => cost r.1)
      (p.rows strict) [] p.roles.zipIdx with
  | .assigned xs _ _ => some xs
  | _ => none

private theorem penalty_eq (cost : R → Nat) (xs : List (R × RGB)) :
    Assignment.penalty p.retain (fun r => cost r.1) p.roles.zipIdx xs = p.changeCost cost xs := by
  simp [Assignment.penalty,changeCost,changed,List.map_map,Function.comp_def]

theorem repairWith_spec (cost : R → Nat) :
    match p.repairWith cost with
    | some xs => p.Valid xs ∧ ∀ ys, p.Valid ys → p.changeCost cost xs ≤ p.changeCost cost ys
    | none => ∀ xs, ¬p.Valid xs := by
  have spec := Assignment.repair_sound (p.compatible strict) p.retain (fun r => cost r.1) (p.rows strict) [] p.roles.zipIdx
  unfold repairWith
  cases h : Assignment.repair (p.compatible strict) p.retain (fun r => cost r.1) (p.rows strict) [] p.roles.zipIdx with
  | invalidRow r =>
    rw [h] at spec
    obtain ⟨m,invalid⟩ := spec
    have bounds := (List.mem_zipIdx (by simpa using m : (r.1,r.2) ∈ p.roles.zipIdx)).2.1
    simp [rows,retain] at invalid
    omega
  | impossible =>
    rw [h] at spec
    exact fun xs ok => spec xs ⟨(p.valid_iff xs).mpr ok,by simp⟩
  | assigned xs _ total =>
    rw [h] at spec
    obtain ⟨ok,_,eq,best⟩ := spec
    refine ⟨(p.valid_iff xs).mp ok.1,fun ys valid => ?_⟩
    rw [← p.penalty_eq cost,← p.penalty_eq cost,← eq]
    exact best ys ⟨(p.valid_iff ys).mpr valid,by simp⟩

theorem repairWith_budget_iff (cost : R → Nat) (budget : Nat) :
    (∃ xs, p.repairWith cost = some xs ∧ p.changeCost cost xs ≤ budget) ↔
      ∃ xs, p.Valid xs ∧ p.changeCost cost xs ≤ budget := by
  have spec := p.repairWith_spec cost
  cases h : p.repairWith cost with
  | none =>
    rw [h] at spec
    simp [spec]
  | some xs =>
    rw [h] at spec
    constructor
    · rintro ⟨ys,eq,bound⟩
      cases eq
      exact ⟨xs,spec.1,bound⟩
    · rintro ⟨ys,valid,bound⟩
      exact ⟨xs,rfl,Nat.le_trans (spec.2 ys valid) bound⟩

/-- Minimize changed roles among choices with definite passes at the given precision. -/
def repair : Option (List (R × RGB)) := p.repairWith (fun _ => 1)

private theorem unit_cost (xs : List (R × RGB)) :
    p.changeCost (fun _ => 1) xs = (p.changed xs).length := by
  unfold changeCost sumBy
  generalize p.changed xs = ys
  induction ys <;> simp_all [Nat.add_comm]

theorem repair_spec :
    match p.repair with
    | some xs => p.Valid xs ∧ ∀ ys, p.Valid ys → (p.changed xs).length ≤ (p.changed ys).length
    | none => ∀ xs, ¬p.Valid xs := by
  have spec := p.repairWith_spec (fun _ => 1)
  unfold repair
  cases h : p.repairWith (fun _ => 1) <;> simpa only [h,unit_cost] using spec

theorem changed_eq {xs : List (R × RGB)} (ok : p.Valid xs) :
    p.changed xs = (xs.filter fun x => x.2 != p.original x.1).map Prod.fst := by
  unfold changed Assignment.unmet Preference.missed
  rw [← ok.1,List.zipIdx_map,List.filter_map,List.map_map]
  conv =>
    rhs
    rw [← List.zipIdx_map_fst 0 xs,List.filter_map,List.map_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  rintro ⟨x,i⟩ mem
  obtain ⟨_,lt,eq⟩ := List.mem_zipIdx mem
  simp at lt eq
  simp [retain,Assignment.Restriction.accepted,lt,eq,bne]

/-- Each repaired pair meets its threshold throughout the computed luminance bounds. -/
theorem repairWith_contrast {cost : R → Nat} {xs : List (R × RGB)} (found : p.repairWith cost = some xs)
    {a b : R} {minimum x y : Rat} (rule : (a,b,minimum) ∈ p.pairs)
    (hx : (SRGB.luminance (p.resolve xs a) p.iterations).contains x)
    (hy : (SRGB.luminance (p.resolve xs b) p.iterations).contains y) :
    minimum ≤ Contrast.ratio x y := by
  have spec := p.repairWith_spec cost
  rw [found] at spec
  have pass := (p.issues_empty_iff _).mp (p.resolved_valid spec.1) a b minimum rule
  have bound := SRGB.contrast_spec _ _ minimum _ hx hy
  rw [pass] at bound
  exact bound

/-- Each repaired pair meets its threshold throughout the computed luminance bounds. -/
theorem repair_contrast {xs : List (R × RGB)} (found : p.repair = some xs)
    {a b : R} {minimum x y : Rat} (rule : (a,b,minimum) ∈ p.pairs)
    (hx : (SRGB.luminance (p.resolve xs a) p.iterations).contains x)
    (hy : (SRGB.luminance (p.resolve xs b) p.iterations).contains y) :
    minimum ≤ Contrast.ratio x y := by
  exact p.repairWith_contrast (cost := fun _ => 1) found rule hx hy

private def proposal := Assignment.solve (p.compatible plausible) (p.rows plausible)

private theorem proposal_iff : p.proposal.isSome ↔ p.Possible := by
  rw [possible_iff,proposal]
  cases h : Assignment.solve (p.compatible plausible) (p.rows plausible) with
  | some xs => exact iff_of_true rfl ⟨xs,(p.matches_iff plausible xs).mp (Assignment.solve_valid _ h)⟩
  | none =>
    exact iff_of_false (by simp) (fun ⟨xs,ok⟩ =>
      (Assignment.solve_none_iff ..).mp h xs ((p.matches_iff plausible xs).mpr ok))

private theorem possible_sublist {xs ys : List (R × R × Rat)} (sub : ys.Sublist xs)
    (h : {p with pairs := xs}.Possible) : {p with pairs := ys}.Possible := by
  obtain ⟨colors,allowed,ok⟩ := h
  refine ⟨colors,fun a m => allowed a ?_,fun a b r m => ok a b r (sub.subset m)⟩
  obtain ⟨rule,mem,part⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp m)
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨rule,sub.subset mem,part⟩)

inductive Diagnosis (Role : Type) where
  | invalid (pair : Role × Role × Rat)
  | empty (role : Role)
  | ready (colors : List (Role × RGB))
  | uncertain (colors : List (Role × RGB))
  | conflict (pairs : List (Role × Role × Rat))
  deriving DecidableEq, Repr

/-- Check thresholds and domains before minimizing edits or isolating a conflict. -/
def diagnose : Diagnosis R :=
  match p.pairs.find? (fun x => x.2.2 < 1) with
  | some rule => .invalid rule
  | none =>
    match p.roles.find? (fun a => (p.choices a).isEmpty) with
    | some a => .empty a
    | none =>
      match p.repair with
      | some xs => .ready xs
      | none =>
        match p.proposal with
        | some xs => .uncertain xs
        | none => .conflict (Assignment.isolate (fun rs => {p with pairs := rs}.proposal.isSome) p.pairs)

def DiagnosisSpec : Diagnosis R → Prop
  | .invalid rule => rule ∈ p.pairs ∧ rule.2.2 < 1
  | .empty a => a ∈ p.roles ∧ p.choices a = []
  | .ready xs => p.Valid xs ∧ ∀ ys, p.Valid ys → (p.changed xs).length ≤ (p.changed ys).length
  | .uncertain xs => p.Matches plausible xs ∧ ∀ ys, ¬p.Valid ys
  | .conflict core =>
    core.Sublist p.pairs ∧ ¬{p with pairs := core}.Possible ∧
      ∀ ys, ys.Sublist core → ys.length < core.length → {p with pairs := ys}.Possible

theorem diagnose_spec : p.DiagnosisSpec p.diagnose := by
  unfold diagnose
  split
  · rename_i h
    have invalid := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true invalid⟩
  split
  · rename_i h
    have empty := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,List.isEmpty_iff.mp empty⟩
  have spec := p.repair_spec
  split
  · rename_i h
    rw [h] at spec
    exact spec
  · rename_i h
    rw [h] at spec
    split
    · rename_i proposal
      exact ⟨(p.matches_iff plausible _).mp (Assignment.solve_valid _ proposal),spec⟩
    · rename_i no
      have bad : ¬p.Possible := by simp [← p.proposal_iff,no]
      exact Assignment.isolate_spec (fun rs => {p with pairs := rs}.proposal.isSome)
        (fun rs => {p with pairs := rs}.Possible) (fun _ => proposal_iff _)
        (fun sub => p.possible_sublist sub) p.pairs bad

end Palette
end Gamelib
