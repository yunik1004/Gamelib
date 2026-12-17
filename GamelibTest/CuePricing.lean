import Gamelib.Logic.Bands.Diff
import Gamelib.Presentation.CuePool.Sizing
import Gamelib.Presentation.CuePricing

namespace GamelibTest.CuePricing
open Gamelib

private abbrev Trace := Timeline Nat (Cue Unit Unit Nat)
private abbrev Pool := CuePool Unit Unit Nat

private def cue (t asset : Nat) : Timed Nat (Cue Unit Unit Nat) := ⟨t,(),(),asset⟩
private def rule (asset : Nat) : CueRule Unit Unit Nat :=
  ⟨⟨0,()⟩,(),[asset,3],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩
private def plan : CuePlan Unit Unit Nat :=
  ⟨⟨[(1,[()]),(2,[()]),(3,[()])]⟩,[rule 1,rule 2]⟩
private def voices : Pool := ⟨⟨0,fun x => if x.asset == 3 then 3 else 1⟩,fun _ => 1⟩
private def slots : Pool := ⟨{limit := 1},fun _ => 3⟩
private def offers := [cue 0 1,cue 1 2,cue 2 3]
private def pair := [cue 0 1,cue 1 2]
private def combined := [cue 2 3]

-- A dominated increase still wins the length tie inside a paid block.
#guard plan.minimumPool? 2 voices [] [] offers == some (1,pair)
#guard plan.cheapestUpgrades? 2 [(voices,.blocks 3 7)] [] [] offers == some (7,combined)
#guard plan.cheapestUpgrades? 2 [(voices,.blocks 2 7)] [] [] offers == some (7,pair)
#guard plan.cheapestUpgrades? 2 [(voices,.fixed 5)] [] [] offers == some (5,combined)
#guard plan.cheapestUpgrades? 2 [(voices,.tiered [(3,0)] 4)] [] [] offers == some (0,combined)
#guard plan.cheapestUpgrades? 2 [(voices,.linear 2)] [slots] [] offers == some (6,combined)
#guard plan.cheapestUpgrades? 2 [(voices,.linear 2)] [slots] [] pair == none
#guard plan.cheapestUpgrades? 2 [] [] [] offers == some (0,combined)
#guard plan.cheapestUpgrades? 2 [(voices,.linear 2)] [] combined [] == some (6,[])
#guard plan.cheapestUpgrades? 2 [(voices,.linear (10^40))] [] [] offers == some (10^40,pair)
#guard plan.cheapestUpgrades? 2 [(voices,.fixed 7),(voices,.linear 2)] [] [] offers == some (9,pair)
#guard plan.chooseCuesWhere? 2 (.priced [(voices,.linear 1)] [] 2) [] offers == some pair
#guard !plan.canChooseCuesWhere 2 (.priced [(voices,.linear 1)] [] 0) [] offers

-- This separate limit counts the fixed recording as well as the new starts.
private def oneStart : CueConstraint Unit Unit Nat where
  test xs := xs.length ≤ 1
  down sub pass := decide_eq_true (Nat.le_trans sub.length_le (of_decide_eq_true pass))

#guard plan.chooseCuesWhere? 2 oneStart [] offers == some combined
#guard !plan.canChooseCuesWhere 2 oneStart [cue 0 1] [cue 1 2]
#guard plan.canChooseCuesWhere 2 oneStart combined []
#guard plan.chooseCuesWhere? 2 oneStart combined [] == some []

private def subsets (xs : Trace) : List Trace :=
  xs.foldr (fun x acc => acc ++ acc.map (x :: ·)) [[]]

-- Every selected slot overlaps at tick 2. Voices last one tick.
private def score (fee : Charge) (xs : Trace) :=
  let peak := ([0,1,2].map fun t => (xs.map fun x =>
    if x.atTime != t then 0 else if x.event.asset == 3 then 3 else 1).sum).max?.getD 0
  fee.cost peak + (xs.length-1)*2

private def check (fee : Charge) (base xs : Trace) (cap : Nat) :=
  let valid := (subsets xs).filter fun ys =>
    plan.accepts 2 (base ++ ys) && (base ++ ys).length ≤ cap
  let rates := [(voices,fee),(slots,Charge.linear 2)]
  match plan.cheapestUpgrades? 2 rates [slots.withLimit cap] base xs with
  | none => valid.isEmpty
  | some (n,ys) => valid.contains ys && score fee (base ++ ys) == n &&
      valid.all fun zs =>
        let m := score fee (base ++ zs)
        n < m || (n == m && ys.length ≤ zs.length)

#guard (subsets [cue 0 1,cue 0 2,cue 1 1,cue 2 2,cue 2 3]).all fun xs =>
  [[],[cue 0 1]].all fun base => [1,2].all fun cap =>
    [Charge.linear 2,.fixed 3,.blocks 2 1,.tiered [(1,0)] 1].all fun fee => check fee base xs cap

private def paid := [(voices,Charge.linear 4),(slots,Charge.linear 2)]
#guard plan.upgradeCurve 2 paid [] [] offers == [(6,pair),(12,combined)]
#guard plan.upgradeCurve 2 paid [slots] [] offers == [(12,combined)]
#guard plan.upgradeCurve 2 paid [slots] [] pair == []
#guard plan.upgradeCurve 2 paid [] combined [] == [(12,[])]
#guard plan.upgradeCurve 2 [(voices,.blocks 3 7)] [] [] offers == [(7,combined)]
#guard plan.upgradeCurve 2 [(voices,.linear (10^40))] [] [] offers ==
  [(10^40,pair),(3*10^40,combined)]
#guard plan.cheapestUpgradesWithin? 2 paid [] 1 [] offers == some (12,combined)
#guard plan.cheapestUpgradesWithin? 2 paid [] 0 [] offers == none
#guard plan.cheapestUpgradesWithin? 2 paid [] 0 combined [] == some (12,[])
#guard !plan.canChooseCuesWithin 2 (.priced paid [] 6) 1 [] offers
#guard plan.canChooseCuesWithin 2 (.priced paid [] 6) 2 [] offers

private def tiers := plan.upgradeBands 2 paid [] [] offers
#guard tiers.map (fun b => (b.first,b.stop,b.output)) ==
  [(0,some 6,none),(6,some 12,some (6,pair)),(12,none,some (12,combined))]
#guard (plan.upgradeBands 2 [] [] [] offers).map (fun b => (b.first,b.stop,b.output)) ==
  [(0,none,some (0,combined))]
#guard (plan.upgradeBands 2 paid [slots] [] pair).map (fun b => (b.first,b.stop,b.output)) ==
  [(0,none,none)]
#guard (plan.upgradeBands 2 paid [] combined []).map (·.output) == [none,some (12,[])]

-- Every reported schedule is optimal at its price. Compare the reusable
-- index with all subsets at each budget, including between price changes.
private def checkCurve (base xs : Trace) (cap : Nat) :=
  let valid := (subsets xs).filter fun ys =>
    plan.accepts 2 (base ++ ys) && (base ++ ys).length ≤ cap
  let cost := fun ys => score (.linear 4) (base ++ ys)
  let rows := plan.upgradeCurve 2 paid [slots.withLimit cap] base xs
  let idx := plan.upgradeIndex 2 paid [slots.withLimit cap] base xs
  let table := Band.table (plan.upgradeBands 2 paid [slots.withLimit cap] base xs)
  rows.Pairwise (fun a b => a.1 < b.1 ∧ b.2.length < a.2.length) &&
    (rows.all fun (n,ys) => valid.contains ys && cost ys == n) &&
    (List.range 16).all fun budget =>
      let choices := valid.filter fun zs => cost zs ≤ budget
      (table.allOutputs budget == [idx.lookup budget]) &&
      match idx.lookup budget with
      | none => choices.isEmpty
      | some (n,ys) => choices.contains ys && cost ys == n && choices.all fun zs =>
        ys.length < zs.length || (ys.length == zs.length && n ≤ cost zs)

#guard (subsets [cue 0 1,cue 0 2,cue 1 1,cue 2 2,cue 2 3]).all fun xs =>
  [[],[cue 0 1]].all fun base => [1,2].all fun cap => checkCurve base xs cap

-- Compare playback independently of the charged price.
private def plays (fee : Charge) :=
  (plan.upgradeBands 2 [(voices,fee)] [] [] offers).map
    (Band.mapOutput (fun result => result.map Prod.snd))
#guard (Band.diff (plays (.blocks 2 7)) (plays (.blocks 3 7))).map
    (fun r => (r.first,r.stop,r.output)) ==
  [(7,some 14,some (some pair),some (some combined))]

end GamelibTest.CuePricing
