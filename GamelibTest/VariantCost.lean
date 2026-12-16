import Gamelib.Verification.VariantCost

open Gamelib VariantPlan
namespace VariantCostTest

def game : System Nat Bool Nat :=
  ⟨0,fun s ok => if ok then some ⟨s+1,[s]⟩ else none⟩

def plan : VariantPlan Nat Bool Nat Nat where
  available s := if s == 2 then [1] else [0,1]
  allows s _ _ u v := u == v || s == 0

def price : Pricing Nat Bool Nat Nat where
  visit s v := if s == 0 then v else 2
  change _ _ out u v := if u == v then 0 else out.signals.sum + 5

#guard plan.minimize game price [] == some ⟨0,[],0⟩
#guard plan.minimize game price [true] == some ⟨0,[0],2⟩
#guard plan.minimize game price [true,true] == some ⟨1,[1,1],5⟩
#guard plan.minimize game price [true,false] == none
#guard plan.minimize game { price with finish := (· == 0) } [true,true] == none
#guard plan.minimize game { price with finish := (· == 1) } [] == some ⟨1,[],1⟩
#guard plan.minimize game {} [true] == some ⟨0,[0],0⟩
#guard plan.minimize game price (List.replicate 1000 true) ==
  some ⟨1,List.replicate 1000 1,2001⟩

-- Price every four-visit path independently, including repeated visits.
def triples := [0,1,2]
def check (mask target : Nat) :=
  let edge := fun u v => mask.testBit (3*u+v)
  let p : VariantPlan Nat Bool Nat Nat :=
    ⟨fun _ => triples,fun _ _ _ => edge⟩
  let fees : Pricing Nat Bool Nat Nat := {
    visit := fun s v => (s+v)%3
    change := fun _ _ _ u v => if u == v then 0 else 2
    finish := (· == target) }
  let costs := triples.flatMap fun a => triples.flatMap fun b => triples.filterMap fun c =>
    if edge a b && edge b c && edge c target then
      let moves := [a != b,b != c,c != target].count true
      some (a+(1+b)%3+(2+c)%3+target+2*moves)
    else none
  (p.minimize game fees [true,true,true]).map Selection.cost == costs.min?
#guard (List.range 512).all fun mask => triples.all (check mask)

end VariantCostTest
