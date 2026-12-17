import Gamelib.Presentation.CuePool

namespace GamelibTest.CuePool
open Gamelib

private abbrev Trace := Timeline Nat (Cue Unit Unit Nat)
private def cue (t id : Nat) : Timed Nat (Cue Unit Unit Nat) := ⟨t,(),(),id⟩
private def need (id : Nat) : CueRule Unit Unit Nat :=
  ⟨⟨0,()⟩,(),[id],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩
private def plan : CuePlan Unit Unit Nat :=
  ⟨⟨[(1,[()]),(2,[()])]⟩,[need 1,need 2]⟩
private def voices (n d : Nat) : CuePool Unit Unit Nat := ⟨{limit := n},fun _ => d⟩
private def mono := voices 1 2
private def weighted : CuePool Unit Unit Nat := ⟨⟨2,(·.asset)⟩,fun _ => 1⟩
private def options := [cue 0 1,cue 1 2,cue 2 2]

#guard mono.firstOverload? options == some 1
#guard weighted.firstOverload? options == none
#guard weighted.firstOverload? [cue 0 1,cue 0 1,cue 0 1] == some 0
#guard (voices 0 0).fits options
#guard (voices 0 1).firstOverload? [] == none
#guard (voices 1 (10^60)).firstOverload? [cue (10^60) 1,cue 1 1] == some (10^60)
#guard mono.loadAt [cue 2 1,cue 2 1] 3 == 2
#guard mono.loadAt [cue 2 1,cue 2 1] 4 == 0
#guard plan.chooseCues? 2 [mono] [] options == some [cue 0 1,cue 2 2]
#guard plan.chooseCues? 2 [mono] [cue 0 1] options == some [cue 2 2]
#guard plan.chooseCues? 2 [mono] [cue 0 1,cue 2 2] [] == some []
#guard plan.chooseCues? 2 [mono] [cue 0 1,cue 1 2] options == none
#guard plan.chooseCues? 2 [voices 2 1,weighted] [] [cue 0 1,cue 0 2] == none
#guard plan.chooseCues? 2 [] [] [cue 0 1,cue 0 2] == some [cue 0 1,cue 0 2]
#guard plan.chooseCues? 1 [] [] options == none

-- The first passing pair is longer than a later shared response.
private def shared : CuePlan Unit Unit Nat :=
  ⟨⟨[(1,[()]),(2,[()]),(3,[()])]⟩,
    [{need 1 with variants := [1,3]},{need 2 with variants := [2,3]}]⟩
#guard shared.chooseCues? 2 [mono] [] [cue 0 1,cue 2 2,cue 2 3] == some [cue 2 3]
#guard shared.chooseCues? 2 [mono,weighted] [] [cue 0 1,cue 2 2,cue 2 3] ==
  some [cue 0 1,cue 2 2]
#guard shared.chooseCues? 2 [mono,weighted] [] [cue 2 2,cue 0 1] == some [cue 2 2,cue 0 1]

private def twice := {plan with rules := [{need 1 with count := ⟨2,2,by decide⟩}]}
#guard twice.chooseCues? 2 [voices 2 1] [] [cue 2 1] == none
#guard twice.chooseCues? 2 [voices 2 1] [] [cue 2 1,cue 2 1] == some [cue 2 1,cue 2 1]
#guard twice.chooseCues? 2 [mono] [] [cue 2 1,cue 2 1] == none

-- A prefix can still be missing a required sound. It cannot undo excess plays.
#guard plan.allowed 2 [cue 0 1]
#guard !plan.accepts 2 [cue 0 1]
#guard !plan.allowed 2 [cue 0 1,cue 1 1]
#guard !plan.allowed 1 []
#guard !plan.allowed 2 [cue 0 3]
#guard !({plan with catalog := ⟨[]⟩}).allowed 2 []

-- Removing redundant offers must retain a cue that also meets an unfilled rule.
private def overlap := {shared with rules :=
  [{need 1 with count := ⟨1,2,by decide⟩,variants := [1,3]},need 3]}
#guard overlap.chooseCues? 2 [] [cue 0 1] [cue 1 1,cue 2 3] == some [cue 2 3]
#guard overlap.chooseCues? 2 [] [] [cue 0 1,cue 1 1,cue 2 3] == some [cue 2 3]

private def banned := {plan with rules := [{need 1 with count := ⟨0,0,by decide⟩},need 2]}
private def many := List.replicate 4096 (cue 0 1)
#guard banned.chooseCues? 2 [mono] [] (many ++ [cue 1 2]) == some [cue 1 2]
#guard plan.chooseCues? 2 [] [] many == none
#guard plan.chooseCues? 2 [] [cue 0 1] (many ++ [cue 1 2]) == some [cue 1 2]
#guard plan.chooseCues? 2 [] [cue 0 1,cue 1 1] [cue 2 2] == none

private def subsets (xs : Trace) : List Trace :=
  xs.foldr (fun x acc => acc ++ acc.map (x :: ·)) [[]]

-- Compare the solver with a per-tick count across all subsets of six candidates.
private def check (offers : Trace) (limit : Nat) (fixed : Trace) :=
  let valid := fun xs : Trace =>
    let all := fixed ++ xs
    plan.accepts 2 all && (List.range 4).all fun t =>
      all.countP (fun x => x.atTime ≤ t && t < x.atTime + 2) ≤ limit
  let choices := (subsets offers).filter valid
  (plan.canChooseCuesWithPools 2 id [voices limit 2] fixed offers == !choices.isEmpty) &&
  match plan.chooseCues? 2 [voices limit 2] fixed offers with
  | none => choices.isEmpty
  | some xs => choices.contains xs && choices.all fun ys => xs.length ≤ ys.length

#guard (subsets ([0,1,2].flatMap fun t => [cue t 1,cue t 2])).all fun offers =>
  [0,1,2].all fun limit => [[],[cue 0 1]].all fun fixed => check offers limit fixed

private def bus (b : Bool) := if b then mono else voices 3 1

#guard plan.canChooseCuesWithPools 2 bus [false,true,true] [] options
#guard !plan.canChooseCuesWithPools 2 bus [true] [cue 0 1] [cue 1 2]
#guard plan.canChooseCuesWithPools 2 bus [] [cue 0 1] [cue 1 2]
#guard !plan.canChooseCuesWithPools 2 bus [] [] [cue 1 2]

#guard plan.diagnosePools 2 bus [false,true] [] options == .chosen [cue 0 1,cue 2 2]
#guard plan.diagnosePools 2 bus [true] [] [cue 0 1] == .unavailable
#guard plan.diagnosePools 1 bus [] [] options == .unavailable
#guard plan.diagnosePools 2 bus [] [cue 0 1,cue 0 2] [] == .chosen []
#guard plan.diagnosePools 2 bus [true,false,true] [cue 0 1,cue 1 2] [] == .conflict [true]
#guard plan.poolWitness? 2 bus [true] [cue 0 1,cue 1 2] [] true == some ([],1)
#guard plan.poolWitness? 2 bus [false] [] [cue 0 1] false == none
#guard plan.poolWitness? 2 bus [false] [] options false == none
#guard plan.poolWitness? 2 bus [false] [cue 0 1,cue 1 2] [] true == none

-- Each bit marks an asset whose demand exceeds this pool's limit.
private def masked (mask : Nat) : CuePool Unit Unit Nat :=
  ⟨⟨1,fun c => if mask.testBit (c.asset-1) then 2 else 1⟩,fun _ => 1⟩
private def variants := {shared with rules := [{need 1 with variants := [1,2,3]}]}
private def offers := [cue 0 1,cue 1 2,cue 2 3]
#guard variants.diagnosePools 2 masked [0,1,2,4] [] offers == .conflict [1,2,4]
#guard variants.poolWitness? 2 masked [1,2,4] [] offers 2 == some ([cue 1 2],1)

private def permits (labels : List Nat) (id : Nat) :=
  labels.all fun mask => !mask.testBit (id-1)

private def checkLabels (labels : List Nat) :=
  match variants.diagnosePools 2 masked labels [] offers with
  | .chosen [x] => offers.contains x && permits labels x.event.asset
  | .conflict core =>
    core ≠ [] && core.Sublist labels && ![1,2,3].any (permits core) &&
    core.all fun label =>
      match variants.poolWitness? 2 masked core [] offers label with
      | some ([x],t) => offers.contains x && x.atTime == t &&
        permits (core.erase label) x.event.asset && label.testBit (x.event.asset-1)
      | _ => false
  | _ => false

#guard (List.range 8).all fun a => (List.range 8).all fun b =>
  (List.range 8).all fun c => checkLabels [a,b,c]

-- The combined cue is shorter, but the separate pair uses less capacity.
private def sizes := [cue 0 3,cue 0 1,cue 2 2]
#guard shared.minimumPool? 2 weighted [] [] sizes == some (2,[cue 0 1,cue 2 2])
#guard shared.poolIncrease? 2 (weighted.withLimit 3) [] [] sizes == some (0,[cue 0 3])
#guard shared.poolIncrease? 2 (weighted.withLimit 1) [] [] sizes == some (1,[cue 0 1,cue 2 2])
#guard shared.poolIncrease? 2 weighted [voices 1 3] [] sizes == some (1,[cue 0 3])
#guard shared.minimumPool? 2 weighted [voices 0 3] [] sizes == none
#guard shared.poolIncrease? 2 weighted [voices 0 3] [] sizes == none
#guard shared.minimumPool? 2 mono [] [] [] == none
#guard shared.minimumPool? 2 (voices 5 0) [] [] sizes == some (0,[cue 0 3])
#guard plan.minimumPool? 2 mono [] [cue 0 1,cue 0 2] [] == some (2,[])
#guard plan.poolIncrease? 2 mono [] [cue 0 1,cue 0 2] [] == some (1,[])
#guard plan.minimumPool? 2 mono [] [cue 0 1] [cue 2 2] == some (1,[cue 2 2])
private def huge : CuePool Unit Unit Nat := ⟨⟨10^40-1,fun _ => 10^40⟩,fun _ => 1⟩
#guard plan.poolIncrease? 2 huge [] [] options == some (1,[cue 0 1,cue 1 2])

-- Enumerate every subset and compute the cost at each tick independently.
private def peak (xs : Trace) :=
  ([0,1,2].map fun t => (xs.map fun x => if x.atTime == t then x.event.asset else 0).sum).max?.getD 0

private def checkSize (offers : Trace) (base : Trace) (limit : Nat) :=
  let valid := (subsets offers).filter fun ys => shared.accepts 2 (base ++ ys)
  let optimal := fun offset (result : Option (Nat × Trace)) =>
    match result with
    | none => valid.isEmpty
    | some (n,xs) => valid.contains xs && n == peak (base ++ xs) - offset &&
      valid.all fun ys =>
        let cost := peak (base ++ ys) - offset
        n < cost || (n == cost && xs.length ≤ ys.length)
  let target := weighted.withLimit limit
  optimal 0 (shared.minimumPool? 2 target [] base offers) &&
    optimal limit (shared.poolIncrease? 2 target [] base offers)

#guard (subsets [cue 0 1,cue 0 2,cue 1 3,cue 2 1,cue 2 2]).all fun xs =>
  [[],[cue 0 1]].all fun fixed => (List.range 4).all fun limit => checkSize xs fixed limit

private def inverse : CuePool Unit Unit Nat := ⟨⟨1,fun c => 4-c.asset⟩,fun _ => 1⟩
private def direct := weighted.withLimit 1

#guard variants.poolFrontier 2 direct inverse [] [] offers == [(0,2),(1,1),(2,0)]
#guard variants.poolChoice? 2 direct inverse [] [] offers (1,1) == some [cue 1 2]
#guard variants.poolChoice? 2 direct inverse [] [] offers (0,1) == none
#guard variants.poolFrontier 2 direct inverse [masked 2] [] offers == [(0,2),(2,0)]
#guard variants.poolFrontier 2 direct inverse [masked 7] [] offers == []
#guard variants.poolFrontier 2 direct inverse [] [cue 0 1] [] == [(0,2)]
#guard variants.poolFrontier 2 direct inverse [] [] [] == []
#guard variants.poolFrontier 2 direct direct [] [] offers == [(0,0)]
#guard shared.poolFrontier 2 weighted (voices 1 3) [] [] sizes == [(0,1),(1,0)]
#guard shared.poolChoice? 2 weighted (voices 1 3) [] [] sizes (0,1) == some [cue 0 1,cue 2 2]
#guard shared.poolChoice? 2 weighted (voices 1 3) [] [] sizes (1,0) == some [cue 0 3]
#guard shared.poolChoice? 2 (weighted.withLimit 3) (voices 2 3) [] [] sizes (0,0) ==
  some [cue 0 3]

-- The second pool holds every selected occurrence until all possible starts have passed.
private def comparePairs (xs fixed : Trace) (limit : Nat) :=
  let valid := (subsets xs).filter fun ys => shared.accepts 2 (fixed ++ ys)
  let cost := fun ys => (peak (fixed ++ ys) - limit,(fixed ++ ys).length - 1)
  let a := weighted.withLimit limit
  let b := voices 1 3
  let pairs := shared.poolFrontier 2 a b [] fixed xs
  let cheaper := fun p q : Nat × Nat => decide (p.1 ≤ q.1 ∧ p.2 ≤ q.2)
  pairs.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) &&
    (valid.all fun ys => pairs.any fun p => cheaper p (cost ys)) &&
    pairs.all fun p =>
      match shared.poolChoice? 2 a b [] fixed xs p with
      | none => false
      | some ys => valid.contains ys && cost ys == p && valid.all fun zs =>
        !cheaper (cost zs) p || (cost zs == p && ys.length ≤ zs.length)

#guard (subsets [cue 0 1,cue 0 2,cue 1 3,cue 2 1,cue 2 2]).all fun xs =>
  [[],[cue 0 1]].all fun fixed => (List.range 4).all fun limit => comparePairs xs fixed limit

end GamelibTest.CuePool
