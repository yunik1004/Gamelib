import Gamelib.Verification.VariantBudget

open Gamelib VariantPlan
namespace VariantBudgetTest

def game : System (Option Bool) Bool Bool :=
  ⟨none,fun s a => if s.isSome then none else some ⟨some a,[a]⟩⟩
def both := [false,true]
def plan : VariantPlan (Option Bool) Bool Bool Bool where
  available
    | none => both
    | some b => [b]
  allows _ _ _ _ _ := true

def fees : Pricing (Option Bool) Bool Bool Bool where
  change _ _ out u v := if u == v then 0 else if out.signals == [true] then 7 else 2

#guard both.all fun a => (plan.minimize game fees [a]).map Selection.cost == some 0
#guard plan.budgetStrategy game both both fees 1 1 == .impossible
#guard plan.budgetStrategy game both both fees 2 0 == .cutoff
#guard plan.budgetStrategy game both both fees 2 1 matches .ready _
#guard plan.budgetStrategy game both both { fees with finish := id } 100 1 == .impossible
#guard plan.budgetStrategy game [true] both { fees with finish := id } 0 1 matches .ready _
#guard plan.budgetStrategy game [] both { fees with finish := fun _ => false } 0 1 == .impossible

def replay (path : List Bool) :=
  match plan.budgetStrategy game both both fees 2 1 with
  | .ready safe => plan.budgetDisplay game both both fees 2 safe path
  | _ => none
#guard replay [] == some ⟨true,[],0⟩
#guard replay [false] == some ⟨true,[false],2⟩
#guard replay [true] == some ⟨true,[true],0⟩
#guard replay [false,true] == none

def loopGame : System Unit Unit Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩
def loopPlan : VariantPlan Unit Unit Unit Bool := ⟨fun _ => both,fun _ _ _ _ _ => true⟩
def rent : Pricing Unit Unit Unit Bool := { visit := fun _ _ => 1 }
#guard loopPlan.budgetStrategy loopGame [()] both rent 0 0 == .impossible
#guard loopPlan.budgetStrategy loopGame [()] both rent 4 1 == .cutoff
#guard loopPlan.budgetStrategy loopGame [()] both rent 4 4 == .impossible
#guard loopPlan.budgetStrategy loopGame [()] both {} 0 0 matches .ready _

-- Enumerate both opening choices and the costs of both forced destinations.
def compare (mask budget : Nat) :=
  let price : Pricing (Option Bool) Bool Bool Bool := {
    visit := fun s v => (mask.testBit (2*s.isSome.toNat+v.toNat)).toNat
    change := fun _ _ _ u v => (mask.testBit (4+2*u.toNat+v.toNat)).toNat }
  let cost := fun u v => price.visit none u + price.change none v ⟨some v,[v]⟩ u v +
    price.visit (some v) v
  let possible := both.any fun u => both.all fun v => cost u v ≤ budget
  match plan.budgetStrategy game both both price budget 1 with
  | .ready safe =>
    possible && both.all fun v =>
      match plan.budgetDisplay game both both price budget safe [v] with
      | some r => r.rest == [v] && r.cost == cost r.first v && r.cost ≤ budget
      | none => false
  | .impossible => !possible
  | .cutoff => false

#guard (List.range 256).all fun mask => (List.range 4).all (compare mask)

#guard plan.minimumBudget game both both fees 1 1 == .overCap
#guard plan.minimumBudget game both both fees 1 (10^12) matches .minimum 2 _
#guard plan.minimumBudget game both both fees 0 10 == .unresolved 2 none
#guard loopPlan.minimumBudget loopGame [()] both {} 0 0 matches .minimum 0 _
#guard loopPlan.minimumBudget loopGame [()] both rent 4 4 == .overCap

-- Renting looks possible until the search sees enough repeated payments.
def rooms : System Bool Unit Unit := ⟨false,fun _ _ => some ⟨true,[]⟩⟩
def styles : VariantPlan Bool Unit Unit Bool := ⟨fun _ => both,fun _ _ _ u v => u == v⟩
def lease : Pricing Bool Unit Unit Bool where
  visit entered buy := if buy then (if entered then 0 else 5) else (if entered then 1 else 0)
def quote := styles.minimumBudget rooms [()] both lease
#guard quote 1 10 matches .unresolved 2 (some (5,_))
#guard quote 1 4 == .unresolved 2 none
#guard quote 4 10 matches .minimum 5 _
#guard match quote 1 10 with
  | .unresolved _ (some (n,table)) =>
    styles.budgetDisplay rooms [()] both lease n table [(),(),()] == some ⟨true,[true,true,true],5⟩
  | _ => false

-- The boundary lemma applies even when inconclusive probes leave holes.
#guard (List.range 256).all fun mask =>
  let probe := fun n => if mask.testBit n then some n else none
  (List.range 8).all fun cap =>
    match Threshold.findWith? probe cap with
    | none => !mask.testBit cap
    | some (n,v) => n == v && n ≤ cap && mask.testBit n && (n == 0 || !mask.testBit (n-1))

end VariantBudgetTest
